(* A successful use has a declared instance in the extended signature.
   All data beyond the private matcher workspace are preserved. *)
needs "../../proof/bijuse_code.ml";;
needs "../../proof/plain_language.ml";;

let ht_bu_ok = new_definition
 `ht_bu_ok ds xs ty <=>
    ?name. ht_symbol (MAP val (xs:byte list)) = SOME name /\
           ht_symbol_instance ds name ty /\ ht_in_language ds (Var (ht_const name) ty)`;;

let HT_BU_OK = prove
 (`!ds xs name pat ty.
    ht_symbol (MAP val (xs:byte list)) = SOME name /\ MEM (name,pat) (ht_symbols ds) /\
    ht_type_ok (ht_arity ds) pat /\ ht_type_ok (ht_arity ds) ty /\
    ht_proper_instance (ht_arity ds) pat ty ==> ht_bu_ok ds xs ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_symbol_instance ds name ty` ASSUME_TAC THENL
   [REWRITE_TAC[ht_symbol_instance;GSYM EX_MEM] THEN EXISTS_TAC `(name:string,pat:type)` THEN
    ASM_REWRITE_TAC[FST;SND] THEN ASM_MESON_TAC[HT_INSTANCE_OF];
    REWRITE_TAC[ht_bu_ok;ht_in_language] THEN EXISTS_TAC `name:string` THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN EXISTS_TAC `name:string` THEN ASM_REWRITE_TAC[]]);;

let HT_BU_POLY = prove
 (`!pc stack tb names types s t.
    ht_poly_site pc stack tb names types s /\ ht_visit_post stack s t ==>
    ht_poly_site pc stack tb names types t`,
  REWRITE_TAC[ht_poly_site] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_visit_post;ht_protected]) THEN
  REWRITE_TAC[ht_protected] THEN ASM_MESON_TAC[]);;

let ht_bu_clear = new_definition
 `ht_bu_clear pc ctx stack rs a xs <=>
    ALLPAIRS nonoverlapping
      (CONS (word pc,396) (CONS (word_add ctx (word 32),8) (CONS (a,LENGTH(xs:byte list)) rs)))
      [(ht_visit_area stack,3145728)]`;;

let ht_bu_live = new_definition
 `ht_bu_live pc ctx stack ra tb names types s <=>
    bytes_loaded s (word pc) ht_bijuse_mc /\ read RBX s = ctx /\
    read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
    ht_poly_site (pc+41) stack tb names types s`;;

let HT_BU_LIVE = prove
 (`!pc ctx stack rs a xs ra tb names types s t.
    ht_bu_clear pc ctx stack rs a xs /\ ht_bu_live pc ctx stack ra tb names types s /\
    ht_visit_post stack s t ==> ht_bu_live pc ctx stack ra tb names types t`,
  REWRITE_TAC[ht_bu_live;ht_bu_clear;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_VISIT_RA) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_visit_post;ht_claim_regs] (ASSUME `ht_visit_post stack s t`)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_BU_POLY THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]] THEN
  MAP_EVERY EXISTS_TAC [`[(ht_visit_area stack,3145728)]`;`s:x86state`] THEN
  ASM_REWRITE_TAC[fst HT_BIJUSE_EXEC]);;

let HT_BU_FIND = prove
 (`!pc ctx stack rs a xs prior ds tms q id.
    ht_bu_clear pc ctx stack rs a xs /\ LENGTH xs < 2 EXP 64 /\
    2 * LENGTH(FILTER ht_subset_entry ds) < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bijuse_mc /\ read RIP s = word pc /\ read RSP s = stack /\
          read RBX s = ctx /\ read (memory :> bytes64 (word_add ctx (word 480))) s = q /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = word(LENGTH(ht_operators ds)) /\
          read R8 s = id /\ read RDI s = a /\ read RSI s = word(LENGTH xs) /\ ht_input s a xs /\
          ht_bij_store rs prior tms q (FILTER ht_subset_entry ds) s)
     (\s. read RIP s = word(pc+25) /\ read RSP s = stack /\ read R8 s = id /\
          (read RAX s = word 0 \/ ht_bl_ok prior ds xs (read RAX s)))
     (ht_visit_post stack)`,
  REWRITE_TAC[ensures;ht_bu_clear;ALLPAIRS;HT_OI_COUNT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [`LENGTH(FILTER ht_subset_entry ds)`,`n:num`] (SPEC_ALL HT_BU_OPEN)) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ALL;ht_visit_area]) THEN NONOVERLAPPING_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_BU_PUSH)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_visit_post] (ASSUME `ht_visit_post stack s t`)) THEN
  MP_TAC(INST [`pc+341`,`pc:num`;`q:int64`,`p:int64`;`word_sub stack (word 8):int64`,`stack:int64`;
    `word(pc+25):int64`,`ra:int64`] (SPEC_ALL HT_BIJLOOKUP_MACHINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MATCH_MP_TAC HT_PROTECTED_INPUT;
     MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `rs:(int64#num)list`] THEN
    MAP_EVERY EXISTS_TAC [`[(ht_visit_area stack,3145728)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_BIJ_FOOTPRINT];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ht_tlu_keep) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub (x:int64) a) a = x`] THEN
  MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_VISIT_BEFORE THEN ASM_REWRITE_TAC[ht_claim_regs]);;

let ht_bijuse_spec =
 `!pc ctx stack rs a xs ra tb names types prior ds tms q id ty.
    ht_bu_clear pc ctx stack rs a xs /\ LENGTH xs < 2 EXP 64 /\
    2 * LENGTH(FILTER ht_subset_entry ds) < 2 EXP 64 /\ ht_signature ds /\
    (!i pat. prior i pat ==> types i pat) /\
    types (val id) ty /\ ht_type_ok (ht_arity ds) ty ==>
    ensures x86
     (\s. ht_bu_live pc ctx stack ra tb names types s /\ read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 (word_add ctx (word 480))) s = q /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = word(LENGTH(ht_operators ds)) /\
          read R8 s = id /\ read RDI s = a /\ read RSI s = word(LENGTH xs) /\ ht_input s a xs /\
          ht_bij_store rs prior tms q (FILTER ht_subset_entry ds) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_bu_ok ds xs ty))
     (ht_visit_post stack)`;;

let ht_bu_advance u =
  MP_TAC(INST [u,`t:x86state`] (SPEC_ALL HT_BU_LIVE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_bu_live])];;

let ht_bu_join t =
  MATCH_MP_TAC HT_VISIT_AFTER THEN EXISTS_TAC t THEN ASM_REWRITE_TAC[];;

let HT_BIJUSE_MACHINE = prove
 (ht_bijuse_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_BU_FIND) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_bu_live]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ht_bu_advance `t:x86state` THEN ASM_CASES_TAC `read RAX t = word 0` THENL
   [HT_CHAIN_TAC(SPEC_ALL HT_BU_BAD) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_BU_BRANCH))) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    ht_bu_join `t:x86state`;ALL_TAC] THEN
  MP_TAC(ASSUME `read RAX t = word 0 \/ ht_bl_ok prior ds xs (read RAX t)`) THEN
  REWRITE_TAC[ASSUME `~(read RAX t = word 0)`;ht_bl_ok] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:string` (X_CHOOSE_THEN `pat:type` STRIP_ASSUME_TAC)) THEN
  MP_TAC(INST [`read RAX t`,`id:int64`;`id:int64`,`ty:int64`] (SPEC_ALL HT_BU_GO)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (ASSUME_TAC o MATCH_MP (SPEC `stack:int64` HT_BU_BRANCH))) THEN
  SUBGOAL_THEN `ht_visit_post stack s u` ASSUME_TAC THENL [ht_bu_join `t:x86state`;ALL_TAC] THEN
  ht_bu_advance `u:x86state` THEN
  SUBGOAL_THEN `ht_type_ok (ht_arity ds) pat` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPEC `name:string` (MATCH_MP HT_SIGNATURE_SCHEMES (ASSUME `ht_signature ds`))) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(INST [`pc+41`,`pc:num`;`read RAX t`,`a:int64`;`id:int64`,`b:int64`;
    `pat:type`,`l:type`;`ty:type`,`r:type`;`ht_arity ds`,`sigty:num->num->bool`]
    (SPEC_ALL HT_SCHEME_PROPER)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THENL
   [ht_bu_join `u:x86state`;CONJ_TAC THENL [ALL_TAC;ht_bu_join `u:x86state`]] THEN
  DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BU_OK THEN
  MAP_EVERY EXISTS_TAC [`name:string`;`pat:type`] THEN ASM_REWRITE_TAC[]);;
