(* The ordinary handler sees one fixed export table for the entire
   call. The slash branch alone can add a label. *)
needs "../outer-proof/export_gate.ml";;

let ht_slash_call = new_definition
 `ht_slash_call a pc stack ctx xs rest s <=>
    bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word(pc+14613) /\
    read RSP s = word_sub stack (word 8) /\
    read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+54) /\
    read RBX s = ctx /\ read RDI s = word_add a (word 1) /\ read RSI s = word(LENGTH xs) /\
    ht_input s (word_add a (word 1)) xs /\
    ht_tail_span (word_add a (word(2 + LENGTH xs))) rest s`;;

let HT_EXPORT_SLASH = prove
 (`!a pc stack ctx c xs rest s t.
    ht_export_route a pc stack ctx (SOME(c,xs,rest)) s /\
    ht_at_branch s t /\ read RIP t = word(pc+14613) ==>
    ht_slash_call a pc stack ctx xs rest t`,
  REWRITE_TAC[ht_export_route;ht_export_call;ht_at_branch;ht_slash_call;ht_tail_span;
    FST;SND;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let ht_with_exports = new_definition
 `ht_with_exports run a bs st s <=> run (ht_exports_of st) a bs st s`;;

let ht_slash_contract = new_definition
 `ht_slash_contract pc stack ctx state_ok keep <=>
    !st bs a c xs rest.
      ht_term_live st /\ ht_drive_region a bs pc stack /\ ht_take_record bs = SOME(c,xs,rest) /\ val c = 47
      ==> hoare x86
       (\s. ht_slash_call a pc stack ctx xs rest s /\ state_ok a bs st s)
       (\s. ht_drive_resume (word_add a (word(2 + LENGTH xs))) rest pc stack ctx (read RAX s) s /\
            keep s /\ (read RAX s = word 0 \/
              ?st'. ht_set_advance (CONS 47 (MAP val xs)) st = SOME st' /\
                state_ok (word_add a (word(2 + LENGTH xs))) rest st' s))`;;

let ht_export_cases_spec =
 `!allow pc stack ctx run save keep goal.
    (!ns. ht_record_contract ht_drive_route allow T pc stack ctx (run ns) (save ns) goal) /\
    (!ns s. save ns s ==> keep s /\ bytes_loaded s (word(pc+14603)) ht_exportgate_mc) /\
    (!s t. ht_drive_frame stack s t ==> keep s ==> keep t) /\
    ht_slash_contract pc stack ctx (ht_with_exports run) keep ==>
    ht_record_contract ht_export_route allow T pc stack ctx (ht_with_exports run) keep goal`;;

let HT_EXPORT_CASES = prove
 (ht_export_cases_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_record_contract] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inner" o REWRITE_RULE[ht_record_contract])
    (CONJUNCTS_THEN2 (LABEL_TAC "save") (CONJUNCTS_THEN2 (LABEL_TAC "keep")
      (LABEL_TAC "slash" o REWRITE_RULE[ht_slash_contract])))) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_with_exports] THEN USE_THEN "inner" (MP_TAC o GEN_ALL o CONJUNCT1 o SPEC `ns:(num list)list`) THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[ht_with_exports] THEN USE_THEN "inner"
      (MP_TAC o GEN_ALL o CONJUNCT1 o CONJUNCT2 o SPEC `ns:(num list)list`) THEN ASM_MESON_TAC[];
    ALL_TAC;ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  (let st = `st:type list#term list#(term list#term)list#(num list)list#ht_rule option` in
   USE_THEN "inner" (fun th ->
    let ok,frame,finish,step =
     match CONJUNCTS(SPEC (mk_comb(`ht_exports_of`,st)) th) with
      | [a;b;c;d] -> a,b,c,d | _ -> failwith "contract" in
    MAP_EVERY (fun (l,h) -> LABEL_TAC l h)
     ["ok",ok;"frame",frame;"finish",finish;"step",step])) THENL
   [DISCH_THEN (fun h -> USE_THEN "finish" (fun th -> LABEL_TAC "eof" (MATCH_MP th h))) THEN
    REWRITE_TAC[hoare;ht_with_exports] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    USE_THEN "eof" HT_CALL_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN REWRITE_TAC[hoare] THEN X_GEN_TAC `s:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "call") (LABEL_TAC "state" o REWRITE_RULE[ht_with_exports])) THEN
  MP_TAC(SPECL [`pc:num`;`val(c:byte)`] HT_EXPORT_GATE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[DIMINDEX_8;ARITH] (ISPEC `c:byte` VAL_BOUND)];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [USE_THEN "call" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_export_route;ht_export_call;FST;SND]) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "ok" (fun th -> USE_THEN "state" (fun st ->
      USE_THEN "save" (fun keep -> ACCEPT_TAC(CONJUNCT2 (MATCH_MP keep (MATCH_MP th st))))));
    ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rip")
     (fun frame -> ASSUME_TAC(MATCH_MP HT_AT_BRANCH frame) THEN
       USE_THEN "frame" (fun th -> USE_THEN "state" (fun h ->
         LABEL_TAC "next" (MATCH_MP (CONJUNCT2(MATCH_MP th (MATCH_MP
           (REWRITE_RULE[subsumed] (SPEC `stack:int64` HT_DISPATCH_FRAME)) frame))) h))))) THEN
  ASM_CASES_TAC `val(c:byte) = 47` THENL
   [REMOVE_THEN "slash" (fun th -> MP_TAC(SPEC_ALL th)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_policy_live]) THEN
    ASM_REWRITE_TAC[ht_with_exports;ht_policy_advance] THEN
    DISCH_THEN (MATCH_MP_TAC o SPEC `u:x86state` o REWRITE_RULE[hoare]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_EXPORT_SLASH THEN
    MAP_EVERY EXISTS_TAC [`c:byte`;`s:x86state`] THEN
    REMOVE_THEN "rip" MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "step" (fun th -> MP_TAC(SPECL
    [`st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
     `bs:byte list`;`a:int64`;`c:byte`;`xs:byte list`;`rest:byte list`] th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CALL_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_EXPORT_REGULAR THEN EXISTS_TAC `s:x86state` THEN
    REMOVE_THEN "rip" MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (fun h -> USE_THEN "save" (ASSUME_TAC o CONJUNCT1 o C MATCH_MP h))
      (DISJ_CASES_THEN STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN FIRST_ASSUM (fun th ->
    let x = rhs(concl th) in if is_comb x && fst(dest_const(rator x)) = "SOME" then
    EXISTS_TAC (rand x) else failwith "next state") THEN
  ASM_REWRITE_TAC[ht_with_exports] THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> ASSUME_TAC
    (MATCH_MP HT_EXPORT_UNCHANGED (CONJ th (REWRITE_RULE[ht_policy_advance] h))))) THEN
  ASM_REWRITE_TAC[]);;

let HT_EXPORT_RECORDS = prove
 (`!mode pc stack ctx run save goal.
    ht_export_contract mode pc stack ctx run save goal <=>
    ht_record_contract ht_export_route T mode pc stack ctx run save goal`,
  REWRITE_TAC[ht_export_contract;ht_record_contract]);;

let ht_export_control_spec =
 `!pc stack ctx run save keep goal.
    (!ns. ht_drive_contract T pc stack ctx (run ns) (save ns) goal) /\
    (!ns s. save ns s ==> keep s /\ bytes_loaded s (word(pc+14603)) ht_exportgate_mc) /\
    (!s t. ht_drive_frame stack s t ==> keep s ==> keep t) /\
    ht_slash_contract pc stack ctx (ht_with_exports run) keep ==>
    ht_export_contract T pc stack ctx (ht_with_exports run) keep goal`;;

let HT_EXPORT_CONTROL = prove
 (ht_export_control_spec,
  REWRITE_TAC[HT_DRIVE_RECORDS;HT_EXPORT_RECORDS] THEN MATCH_ACCEPT_TAC (SPEC `T` HT_EXPORT_CASES));;
