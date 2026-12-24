(* The dispatcher's fallthrough is the entry for every remaining opcode,
   including the special EOF call. *)
needs "../outer-proof/keep.ml";;

let ht_tail_call = new_definition
 `ht_tail_call a xs k pc stack ctx ret s <=>
     read RIP s = word(pc + 4904) /\ read RSP s = word_sub stack (word 8) /\
     read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+ret) /\
     read RBX s = ctx /\ read RCX s = ctx /\ read RDX s = word k /\
     read RDI s = a /\ read RSI s = word(LENGTH xs) /\ ht_input s a xs`;;

let ht_tail_span = new_definition
 `ht_tail_span a rest s <=>
    read R12 s = a /\ read R13 s = word(LENGTH rest) /\ ht_input s a rest`;;

let HT_DISPATCH_SKIP = prove
 (`!k. k < 256 /\ ~ht_declaration_opcode k ==> ht_dispatch_offset (word k) = 4675`,
  REWRITE_TAC[ht_declaration_opcode;ht_dispatch_offset;DE_MORGAN_THM;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 18446744073709551616`]);;

let HT_DISPATCH_FRAME = prove
 (`!stack. (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])
          subsumed ht_drive_frame stack`,
  REWRITE_TAC[ht_drive_frame;SOME_FLAGS] THEN GEN_TAC THEN SUBSUMED_MAYCHANGE_TAC);;

let HT_BRANCH_CALL = prove
 (`!s t a xs k pc stack ctx ret.
    ht_drive_call a xs k pc stack ctx ret s /\ ht_at_branch s t /\ read RIP t = word(pc+4904)
    ==> ht_tail_call a xs k pc stack ctx ret t /\
        (!q rest. ht_tail_span q rest s ==> ht_tail_span q rest t)`,
  REWRITE_TAC[ht_tail_call;ht_drive_call;ht_at_branch;ht_tail_span;ht_input;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_THROUGH_DISPATCH = prove
 (`!pc layout stack classes aux keep.
    ht_place layout pc stack classes /\ ht_aux_drive stack aux keep ==>
    !a xs k ret p bs st s post.
      k < 256 /\ ~ht_declaration_opcode k /\
      ht_drive_call a xs k pc stack (FST layout) ret s /\
      ht_ready pc stack layout classes aux keep p bs st s /\
      (!t. ht_tail_call a xs k pc stack (FST layout) ret t /\
           ht_ready pc stack layout classes aux keep p bs st t /\
           (!q rest. ht_tail_span q rest s ==> ht_tail_span q rest t)
         ==> eventually x86 post t)
      ==> eventually x86 post s`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "preserve" o MATCH_MP HT_READY_CORE) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bound")
    (CONJUNCTS_THEN2 (LABEL_TAC "op") (CONJUNCTS_THEN2 (LABEL_TAC "call")
      (CONJUNCTS_THEN2 (LABEL_TAC "ready") (LABEL_TAC "continue"))))) THEN
  HT_CHAIN_TAC(SPECL [`word k:int64`;`pc+229`] HT_DISPATCH) THENL
   [USE_THEN "ready" (STRIP_ASSUME_TAC o REWRITE_RULE[HT_READY_PARTS;ht_static]) THEN
    USE_THEN "call" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_drive_call]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  ASM_SIMP_TAC[HT_DISPATCH_SKIP;ARITH_RULE `(pc+229)+4675 = pc+4904`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rip") (LABEL_TAC "frame")) THEN
  W(fun (asl,_) ->
    STRIP_ASSUME_TAC(MATCH_MP HT_BRANCH_CALL (CONJ (assoc "call" asl)
      (CONJ (MATCH_MP HT_AT_BRANCH (assoc "frame" asl)) (assoc "rip" asl))))) THEN
  USE_THEN "continue" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "frame" (fun f -> USE_THEN "preserve" (fun h ->
    MATCH_MP_TAC(CONJUNCT2 (MATCH_MP h (MATCH_MP
      (REWRITE_RULE[subsumed] (SPEC `stack:int64` HT_DISPATCH_FRAME)) f))))) THEN
  ASM_REWRITE_TAC[]);;

let ht_remainder = new_definition
 `ht_remainder use_sets pc stack ctx state_ok keep goal <=>
    (!st a. ht_policy_live use_sets st /\ ht_drive_region a [] pc stack ==>
      hoare x86
       (\s. ht_tail_call a [] 0 pc stack ctx 77 s /\ state_ok a [] st s)
       (\s. bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word(pc + 77) /\
            read RSP s = stack /\ keep s /\
            ht_drive_verdict goal (ht_finish_state st) (read RAX s))) /\
    (!st bs a c xs rest.
      ht_policy_live use_sets st /\ ht_drive_region a bs pc stack /\ ht_take_record bs = SOME(c,xs,rest) /\
      ~ht_declaration_opcode (val c)
      ==> hoare x86
       (\s. ht_tail_call (word_add a (word 1)) xs (val c) pc stack ctx 54 s /\
            ht_tail_span (word_add a (word(2 + LENGTH xs))) rest s /\ state_ok a bs st s)
       (\s. ht_drive_resume (word_add a (word(2 + LENGTH xs))) rest pc stack ctx (read RAX s) s /\
            keep s /\ (read RAX s = word 0 \/
              ?st'. ht_policy_advance use_sets (CONS (val c) (MAP val xs)) st = SOME st' /\
                   state_ok (word_add a (word(2 + LENGTH xs))) rest st' s)))`;;

let ht_control_spec =
 `!use_sets pc stack layout classes aux keep goal.
    ht_place layout pc stack classes /\ ht_aux_frame layout stack aux keep /\
    ht_remainder use_sets pc stack (FST layout) (ht_ready pc stack layout classes aux keep) keep goal ==>
    ht_drive_contract use_sets pc stack (FST layout) (ht_ready pc stack layout classes aux keep) keep goal`;;

let HT_POLICY_DECL = prove
 (`!k. ht_declaration_opcode k ==> ~(k = 116)`,
  REWRITE_TAC[ht_declaration_opcode] THEN ARITH_TAC);;

(* When declarations have already been dispatched, the continuation
   needs to preserve the auxiliary data only across driver frames. *)
let ht_record_contract = new_definition
 `ht_record_contract route allow use_sets pc stack ctx state_ok keep goal <=>
    (!s a bs st. state_ok a bs st s ==> keep s) /\
    (!s t. ht_drive_frame stack s t ==>
           (keep s ==> keep t) /\ (!a bs st. state_ok a bs st s ==> state_ok a bs st t)) /\
    (!st a. ht_policy_live use_sets st /\ ht_drive_region a [] pc stack ==>
      hoare x86
       (\s. ht_drive_call a [] 0 pc stack ctx 77 s /\ state_ok a [] st s)
       (\s. bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word(pc + 77) /\
            read RSP s = stack /\ keep s /\
            ht_drive_verdict goal (ht_finish_state st) (read RAX s))) /\
    (!st bs a c xs rest.
      ht_policy_live use_sets st /\ ht_drive_region a bs pc stack /\ ht_take_record bs = SOME(c,xs,rest) /\
      (allow \/ ~ht_declaration_opcode (val c))
      ==> hoare x86
       (\s. route a pc stack ctx (SOME(c,xs,rest)) s /\ state_ok a bs st s)
       (\s. ht_drive_resume (word_add a (word(2 + LENGTH xs))) rest pc stack ctx (read RAX s) s /\
            keep s /\ (read RAX s = word 0 \/
              ?st'. ht_policy_advance use_sets (CONS (val c) (MAP val xs)) st = SOME st' /\
                   state_ok (word_add a (word(2 + LENGTH xs))) rest st' s)))`;;

let HT_DRIVE_RECORDS = prove
 (`!mode pc stack ctx run save goal.
    ht_drive_contract mode pc stack ctx run save goal <=>
    ht_record_contract ht_drive_route T mode pc stack ctx run save goal`,
  REWRITE_TAC[ht_drive_contract;ht_record_contract]);;

let ht_control_cases_spec =
 `!allow use_sets pc stack layout classes aux keep goal.
    (allow ==> ht_aux_frame layout stack aux keep) /\
    ht_place layout pc stack classes /\ ht_aux_drive stack aux keep /\
    ht_remainder use_sets pc stack (FST layout) (ht_ready pc stack layout classes aux keep) keep goal ==>
    ht_record_contract ht_drive_route allow use_sets pc stack (FST layout) (ht_ready pc stack layout classes aux keep) keep goal`;;

let HT_CONTROL_CASES = prove
 (ht_control_cases_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "decl") MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [CONJ_ASSOC] THEN REWRITE_TAC[ht_remainder;ht_record_contract] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "setup") (CONJUNCTS_THEN2 (LABEL_TAC "eof") (LABEL_TAC "step"))) THEN
  USE_THEN "setup" (LABEL_TAC "skip" o MATCH_MP HT_THROUGH_DISPATCH) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[HT_READY_PARTS] THEN MESON_TAC[];
    USE_THEN "setup" (ACCEPT_TAC o MATCH_MP HT_READY_CORE);
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[hoare] THEN
    X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
    USE_THEN "skip" (fun th -> MATCH_MP_TAC(SPECL [`a:int64`;`[]:byte list`;`0`;`77`;
      `a:int64`;`[]:byte list`;`st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
      `s:x86state`] th)) THEN
    ASM_REWRITE_TAC[ht_declaration_opcode;ARITH] THEN
    GEN_TAC THEN STRIP_TAC THEN USE_THEN "eof" (fun th -> FIRST_ASSUM
      (fun h -> MATCH_MP_TAC(REWRITE_RULE[hoare] (MATCH_MP th h)))) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  ASM_CASES_TAC `ht_declaration_opcode (val(c:byte))` THENL
   [SUBGOAL_THEN `allow:bool` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_SIMP_TAC[HT_POLICY_NONCLAIM;HT_POLICY_DECL] THEN
    USE_THEN "setup" (fun h -> USE_THEN "decl" (fun d ->
      MATCH_MP_TAC(MATCH_MP HT_DECL_HANDLER (CONJ (CONJUNCT1 h) (MP d (ASSUME `allow:bool`)))))) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[hoare;ht_drive_route;FST;SND;GSYM ht_tail_span] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  USE_THEN "skip" (fun th -> MATCH_MP_TAC(SPECL [`word_add a (word 1):int64`;`xs:byte list`;
    `val(c:byte)`;`54`;`a:int64`;`bs:byte list`;
    `st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
    `s:x86state`] th)) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[DIMINDEX_8;ARITH] (ISPEC `c:byte` VAL_BOUND)] THEN
  GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "step" (MP_TAC o SPECL
     [`st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
      `bs:byte list`;`a:int64`;`c:byte`;`xs:byte list`;`rest:byte list`]) THEN
  ASM_REWRITE_TAC[hoare] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let HT_CONTROL = prove
 (ht_control_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_DRIVE_RECORDS] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_CONTROL_CASES THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (MATCH_ACCEPT_TAC o MATCH_MP HT_AUX_DRIVE));;
