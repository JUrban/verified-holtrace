(* The successful comparison consumes the exact prefix of the
   manifest. The call leaves the cursor update to the installer. *)
needs "../../proof/anames_frame.ml";;

let ht_nm_fields = `CONS (n:string) (CONS a (CONS r vs))`;;
let ht_nm_pins = `pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`;;

let ht_nm_live_tac s t =
  MP_TAC(INST [s,`s:x86state`;t,`t:x86state`;ht_nm_fields,`fields:string list`] (SPEC_ALL HT_NM_LIVE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (fun th ->
    ASSUME_TAC th THEN STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [ht_nm_live] th))];;

let ht_nm_site_tac =
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o GEN_REWRITE_RULE I [ht_nm_site]) THEN
  SUBGOAL_THEN `nonoverlapping (word pc:int64,328) (word_sub stack (word 8),8)`
    ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC];;

let ht_nm_pins_spec =
 `!pc stack ra ctx buf pin pins ds prior rs p i ptr zs n a r vs id.
   ht_nm_site pc stack ctx buf pin pins ds rs ptr zs (CONS n (CONS a (CONS r vs))) ==>
   ensures x86
     (\s. ht_nm_live pc stack ra ctx buf pin pins ds prior rs p i ptr zs (CONS n (CONS a (CONS r vs))) s /\
          read RIP s = word pc /\ read RSP s = stack /\ read R11 s = id)
     (\s. read RIP s = word(pc+26) /\ read RSP s = stack /\ read R8 s = id /\
         (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?xs ys more. MAP SND (MAP FST pins) = CONS xs (CONS ys more) /\
                ht_symbol (MAP val xs) = SOME a /\ ht_symbol (MAP val ys) = SOME r))
     (ht_nm_frame stack)`;;

let HT_NM_STACK = WORD_RULE `word_add (word_sub stack (word 8)) (word 8):int64 = stack`;;

let HT_NM_PINS = prove
 (ht_nm_pins_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ht_nm_site_tac THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_nm_live]) THEN
  MP_TAC(INST [mk_icomb(`LENGTH:A list->num`,ht_nm_pins),`n:num`] (SPEC_ALL HT_NM_OPEN)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_NM_CALL_FRAME)) THEN ht_nm_live_tac `s:x86state` `t:x86state` THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_NM_PINS_BYTES) THEN
  MP_TAC(SPECL [`pc+202`;`word_sub stack (word 8):int64`;`word(pc+26):int64`;
    `MAP FST (pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)`;
    `pin:int64`;`buf:int64`;`ptr:int64`;`zs:byte list`;`n:string`;`a:string`;`r:string`;`vs:string list`]
    HT_APINS_DESCRIPTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_MAP];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_SIMP_TAC[LENGTH_MAP;HT_MF_ROWS];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_NM_PINS_FRAME))) THEN
  REWRITE_TAC[HT_NM_STACK] THEN DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_NM_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_NM_FIELD = prove
 (`!n a r vs ptr zs buf s. ht_ds_rows ptr zs (CONS n (CONS a (CONS r vs))) buf s ==>
    ?op. LENGTH op <= LENGTH zs /\ ht_symbol (MAP val op) = SOME n /\
         read (memory :> bytes64 buf) s = ptr /\
         read (memory :> bytes64 (word_add buf (word 8))) s = word(LENGTH op) /\ ht_input s ptr op`,
  REWRITE_TAC[ht_ds_rows] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `bs:byte list` THEN ASM_REWRITE_TAC[LENGTH_APPEND;LE_ADD]);;

let ht_nm_scan_spec =
 `!pc stack ra ctx buf pin pins ds prior rs p i ptr zs n a r vs id.
   ht_nm_site pc stack ctx buf pin pins ds rs ptr zs (CONS n (CONS a (CONS r vs))) ==>
   ensures x86
     (\s. ht_nm_live pc stack ra ctx buf pin pins ds prior rs p i ptr zs (CONS n (CONS a (CONS r vs))) s /\
          read RIP s = word(pc+26) /\ read RSP s = stack /\ read R8 s = id /\ read RAX s = word 1)
     (\s. read RIP s = word(pc+58) /\ read RSP s = stack /\ read R8 s = id /\
         (read RAX s = word 0 \/
           ~MEM n (MAP FST (ht_operators ds)) /\
           ?op. LENGTH op <= LENGTH zs /\ ht_symbol (MAP val op) = SOME n /\
                read RDI s = ptr /\ read RSI s = word(LENGTH op) /\ ht_input s ptr op))
     (ht_nm_frame stack)`;;

let HT_NM_DIRECTORY = prove
 (ht_nm_scan_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ht_nm_site_tac THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_nm_live]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_b_directory]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_NM_FIELD) THEN
  MP_TAC(INST [`LENGTH(op:byte list)`,`len:num`;`LENGTH(ht_operators ds)`,`m:num`] (SPEC_ALL HT_NM_SCAN)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_NM_CALL_FRAME)) THEN ht_nm_live_tac `s:x86state` `t:x86state` THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_NM_FRESH_BYTES) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_b_directory]) THEN
  SUBGOAL_THEN `ht_input t ptr op` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [`ht_nm_writes stack`;`s:x86state`] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_nm_frame]) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ht_nm_writes;ALL] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`ht_operators ds`;`prior:num->type->bool`;`pc+272`;`p:int64`;`ptr:int64`;
    `op:byte list`;`n:string`;`word_sub stack (word 8):int64`;`word(pc+58):int64`] HT_OPFRESH_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_CATALOG_STORE THEN
    EXISTS_TAC `rs:(int64#num)list` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2 MP_TAC
    (fun th -> STRIP_ASSUME_TAC (REWRITE_RULE[ht_tlu_base] th) THEN
      STRIP_ASSUME_TAC (MATCH_MP (SPEC `stack:int64` HT_NM_FRESH_FRAME) th))) THEN
  REWRITE_TAC[HT_NM_STACK] THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  TRY(CONJ_TAC THENL
    [DISJ2_TAC THEN EXISTS_TAC `op:byte list` THEN ht_tlu_memory_tac;ALL_TAC]) THEN
  MATCH_MP_TAC HT_NM_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_NM_FINISH = prove
 (`!pc stack ra ctx id ptr op m.
    nonoverlapping (word pc,328) (word_sub stack (word 8),8) /\
    nonoverlapping (word_sub stack (word 8),8) (ptr,LENGTH op) /\ LENGTH op < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_anames_mc /\ read RIP s = word(pc+58) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read R8 s = id /\ ~(read RAX s = word 0) /\
          read RDI s = ptr /\ read RSI s = word(LENGTH op) /\ ht_input s ptr op /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = word m)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read R11 s = id /\ read RAX s = ht_opnumber m (MAP val op))
     (ht_nm_frame stack)`,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [`read RAX s`,`z:int64`;`LENGTH(op:byte list)`,`len:num`] (SPEC_ALL HT_NM_INDEX)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun h ->
    ASSUME_TAC (MATCH_MP (SPEC `stack:int64` HT_NM_GATE_FRAME) h) THEN
    ASSUME_TAC (MATCH_MP (prove (`!s t. ht_nm_gate s t ==> read memory t = read memory s`,
      REWRITE_TAC[ht_nm_gate] THEN HT_READ_FRAME_TAC)) h))) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_NM_INDEX_BYTES) THEN
  MP_TAC(SPECL [`op:byte list`;`ptr:int64`;`m:num`;`pc+74`;`stack:int64`;`ra:int64`] HT_OPINDEX_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[fst HT_OPINDEX_EXEC] THEN NONOVERLAPPING_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ht_an_mem_tac; ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_NM_INDEX_FRAME)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_NM_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;
