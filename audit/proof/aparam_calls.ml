(* The outer return word remains live even on rejection. After
   interning the graph can have changed, so the second call takes
   the strengthened declaration invariant from the first one. *)
needs "../../proof/aparam_frame.ml";;

let ht_pa_intern_spec =
 `!pc stack ra arr layout prior old tys tms a xs vs row j r.
    ht_pa_site pc stack arr layout a xs row (LENGTH vs) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_aparam_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = FST layout /\ read RBP s = j /\ read R14 s = r /\ read RDI s = arr /\
          read R12 s = word(LENGTH vs) /\ read R13 s = row /\
          ht_known prior old layout tys tms s /\ ht_ds_rows a xs vs row s)
     (\s. ht_pa_saved stack j r ra s /\
          ht_av_answer layout prior old tys tms vs (word_sub stack (word 24)) (word(pc+11)) s)
     (ht_pa_frame layout stack arr (LENGTH vs))`;;

let ht_pa_start =
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_pa_site;ALLPAIRS;ALL] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_PA_CLEAR) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_PA_SPACE o REWRITE_RULE[ALL]) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC;;

let ht_pa_stack st =
  SUBGOAL_THEN (list_mk_comb(`ht_pa_frame`,[ht_chn_layout;`stack:int64`;`arr:int64`;
    ht_av_count;`s:x86state`;st])) ASSUME_TAC THENL
   [MATCH_MP_TAC HT_PA_STACK_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC];;

let ht_pa_code st =
  MP_TAC(INST [ht_av_count,`n:num`;st,`t:x86state`] (SPEC_ALL HT_PA_CODE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL];DISCH_TAC];;

let HT_PA_INTERN = prove
 (ht_pa_intern_spec,
  ht_pa_start THEN
  MP_TAC(SPEC_ALL HT_PA_PUSH) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_PA_PUSH_KEEP)) THEN
  ht_pa_stack `t:x86state` THEN ht_pa_code `t:x86state` THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_PA_VECTOR_BYTES) THEN
  SUBGOAL_THEN `ht_pa_saved stack j r ra t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_pa_saved] THEN MATCH_MP_TAC HT_WORD_FRAME THEN
    MAP_EVERY EXISTS_TAC [`[(word_sub stack (word 24):int64,24)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ALL] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  MP_TAC(INST [`pc+717`,`pc:num`;`word_sub stack (word 24):int64`,`stack:int64`;
     `word(pc+11):int64`,`ra:int64`] (SPEC_ALL HT_AVECTOR_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_claim_regs]) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_KNOWN_KEEP THEN
      MAP_EVERY EXISTS_TAC [`s:x86state`;`[(word_sub stack (word 24):int64,24)]`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
       [`[(a:int64,LENGTH(xs:byte list));(row:int64,16*LENGTH(vs:string list))]`;
        `[(word_sub stack (word 24):int64,24)]`;`s:x86state`] THEN
      RULE_ASSUM_TAC (REWRITE_RULE[ALL]) THEN ASM_REWRITE_TAC[HT_DS_ROWS_FOOTPRINT;ALLPAIRS;ALL] THEN
      CONJ_TAC THEN NONOVERLAPPING_TAC];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_PA_SAVE THEN MAP_EVERY EXISTS_TAC
     [`ht_pa_vector layout stack arr (LENGTH(vs:string list))`;`t:x86state`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_av_exit;ht_pa_vector]) THEN
    REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN ASM_REWRITE_TAC[ht_pa_vector];
    MATCH_MP_TAC HT_PA_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_PA_VECTOR_FRAME THEN ASM_REWRITE_TAC[]]);;

let ht_pa_cover_spec =
 `!pc stack ra arr layout prior old tys tms a xs vs row j r i p.
    ht_pa_site pc stack arr layout a xs row (LENGTH vs) /\ ht_slot tms j p /\
    LENGTH tms < 2 EXP 64 /\ ~(i = word 0) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_aparam_mc /\ read RIP s = word(pc+11) /\
          read RSP s = word_sub stack (word 16) /\ read RAX s = i /\ read RBX s = FST layout /\
          ht_pa_saved stack (word j) r ra s /\
          ht_known (ht_add_graph prior (val i) (ht_tyargs (MAP Tyvar vs))) old layout tys tms s)
     (\s. read RIP s = word(pc+26) /\ read RSP s = word_sub stack (word 24) /\
          read (memory :> bytes64 (word_sub stack (word 24))) s = i /\
          ht_pa_saved stack (word j) r ra s /\ ht_ac_flag (ht_ac_closed vs p) s /\
          ht_known (ht_add_graph prior (val i) (ht_tyargs (MAP Tyvar vs))) old layout tys tms s)
     (ht_pa_frame layout stack arr (LENGTH vs))`;;

let ht_pa_call_offsets =
 [WORD_RULE `word_add (word_sub (x:int64) (word 72)) (word 40) = word_sub x (word 32)`;
  WORD_RULE `word_add (word_sub (x:int64) (word 72)) (word 48) = word_sub x (word 24)`];;

let HT_PA_COVER = prove
 (ht_pa_cover_spec,
  ht_pa_start THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_av_site]) THEN
  MP_TAC(INST [`word j:int64`,`j:int64`] (SPEC_ALL HT_PA_NEXT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_pa_saved]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_PA_NEXT_KEEP)) THEN
  ht_pa_stack `t:x86state` THEN ht_pa_code `t:x86state` THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_PA_CHECK_BYTES) THEN
  SUBGOAL_THEN `ht_pa_saved stack (word j) r ra t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_PA_SAVE THEN MAP_EVERY EXISTS_TAC
      [`[(word_sub stack (word 32):int64,16)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ALL] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  MP_TAC(INST [`pc+32`,`pc:num`;`ht_pa_area stack`,`area:int64`;
    `word(pc+26):int64`,`ra:int64`] (SPEC_ALL HT_APCHECK_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_claim_regs]) THEN ASM_REWRITE_TAC (ht_pa_area::ht_pa_call_offsets) THEN
    MATCH_MP_TAC HT_KNOWN_KEEP THEN
    MAP_EVERY EXISTS_TAC [`s:x86state`;`[(word_sub stack (word 32):int64,16)]`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  SUBGOAL_THEN `word_add (ht_pa_area stack) (word 48) = word_sub stack (word 24)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC (ht_pa_area::ht_pa_call_offsets);ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_WORD_FRAME THEN MAP_EVERY EXISTS_TAC
      [`[(ht_visit_area (ht_pa_area stack),3145768)]`;`t:x86state`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ht_visit_area;ht_pa_area]) THEN
    ASM_REWRITE_TAC[ALL;ht_visit_area;ht_pa_area] THEN NONOVERLAPPING_TAC;
    MATCH_MP_TAC HT_PA_SAVE THEN MAP_EVERY EXISTS_TAC
      [`[(ht_visit_area (ht_pa_area stack),3145768)]`;`t:x86state`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ht_visit_area;ht_pa_area]) THEN
    ASM_REWRITE_TAC[ALL;ht_visit_area;ht_pa_area] THEN NONOVERLAPPING_TAC;
    MATCH_MP_TAC HT_PA_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_PA_STACK_FRAME THEN ASM_REWRITE_TAC[]]);;
