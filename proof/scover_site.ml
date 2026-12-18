(* The hypothesis search uses two ranges of stable archive roots. *)
needs "../../proof/scover.ml";;

let ht_cv_list = new_recursive_definition list_RECURSION
 `(ht_cv_list (roots:int64->ht_local->bool) a x [] <=> a = x) /\
  (ht_cv_list roots a x (CONS l ls) <=>
     ~(a = x) /\ roots a l /\ ht_cv_list roots (word_add a (word 8)) x ls)`;;

let ht_cv_data = new_definition
 `ht_cv_data pc ctx slots cache base masks nodes named types p il roots s <=>
    bytes_loaded s (word pc) ht_scover_mc /\
    ht_sc_codes (pc+44) ctx slots cache base masks nodes named types p il s /\
    !a l. roots a l ==> ht_sc_root slots cache nodes a l s`;;

let ht_cv_place = new_definition
 `ht_cv_place pc stack ctx slots cache base masks nodes named types p il roots s <=>
    nonoverlapping (word pc,375) (ht_sc_area stack 49216) /\
    ht_codes nodes /\ ht_codes types /\ LENGTH il < 2 EXP 64 /\
    !t. ht_protected [ht_sc_area stack 49216] s t ==>
      ht_cv_data pc ctx slots cache base masks nodes named types p il roots t`;;

let ht_cv_env = new_definition
 `ht_cv_env pc stack ctx slots cache base masks nodes named types p il roots s <=>
    ht_cv_place pc stack ctx slots cache base masks nodes named types p il roots s /\
    ht_sc_args ctx base masks named p il s`;;

let ht_cv_args = ht_sc_site_args @ [`roots:int64->ht_local->bool`];;

let ht_cv_env_tm =
 `ht_cv_env pc stack ctx slots cache base masks nodes named types p il roots s`;;

let HT_CV_BYTES = prove
 (`!pc stack ctx slots cache base masks nodes named types p il roots s.
    ht_cv_env pc stack ctx slots cache base masks nodes named types p il roots s ==>
    bytes_loaded s (word pc) ht_scover_mc`,
  REWRITE_TAC[ht_cv_env;ht_cv_place;ht_cv_data;ht_protected] THEN MESON_TAC[]);;

let HT_CV_KEEP = prove
 (`!pc stack ctx slots cache base masks nodes named types p il roots s t.
    ht_cv_env pc stack ctx slots cache base masks nodes named types p il roots s /\
    ht_sc_post stack 49216 s t ==>
    ht_cv_env pc stack ctx slots cache base masks nodes named types p il roots t`,
  REWRITE_TAC[ht_cv_env;ht_cv_place] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_sc_post;ht_protected]) THEN
    REWRITE_TAC[ht_protected] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[HT_SC_ARGS]]);;

let HT_CV_RO = prove
 (`!s t. ht_cv_ro s t ==> ht_sm_args_keep s t /\
    read memory t = read memory s /\ read RSP t = read RSP s`,
  REWRITE_TAC[ht_cv_ro;ht_sm_args_keep;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_CV_CALL_KEEP = prove
 (`!stack s t. ht_cv_call_frame stack s t ==> ht_sc_post stack 49216 s t /\
    read R9 t = read R9 s /\ read R10 t = read R10 s /\ read R11 t = read R11 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\ read RBP t = read RBP s`,
  REWRITE_TAC[ht_cv_call_frame;ht_sc_post;ht_sc_area;ht_sm_args_keep;ht_claim_regs] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [CONJ_TAC THEN POP_ASSUM MP_TAC THENL [HT_READ_FRAME_TAC;HT_PROTECT_TAC];
    POP_ASSUM MP_TAC THEN HT_READ_FRAME_TAC]);;

let HT_CV_SUB = prove
 (`!pc stack ctx slots cache base masks nodes named types p il roots a b l r s.
    ht_cv_env pc stack ctx slots cache base masks nodes named types p il roots s /\
    roots a l /\ roots b r ==>
    ht_sc_site (pc+44) (word_sub stack (word 8)) ctx slots cache base masks nodes named types p il s /\
    (!t. ht_protected [ht_sc_area (word_sub stack (word 8)) 49208] s t ==>
       ht_sc_root slots cache nodes a l t /\ ht_sc_root slots cache nodes b r t)`,
  REWRITE_TAC[ht_cv_env;ht_cv_place;ht_sc_site;ht_sc_area;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN NONOVERLAPPING_TAC;ALL_TAC;ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `t:x86state` th)) THEN
  (ANTS_TAC THENL
    [REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC;
     REWRITE_TAC[ht_cv_data] THEN STRIP_TAC THEN ASM_MESON_TAC[]]));;
