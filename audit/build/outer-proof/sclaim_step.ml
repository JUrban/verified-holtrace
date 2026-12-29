(* Bridge from actual images to a named sequent in the theorem store.
   Use the candidate's projected IDs only for the distinctness check. *)
needs "../outer-proof/sclaim_run.ml";;
needs "../../proof/projected.ml";;
needs "../outer-proof/ranges.ml";;

let HT_SL_MAP = prove
 (`!h il. MAP (ht_lreplace (ht_simage il)) (ht_local_list h) =
           MAP (ht_lreplace (ht_limage il)) (ht_local_list h)`,
  REWRITE_TAC[ht_local_list] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP;HT_SIMAGE;HT_LOCAL_VSUBST]);;

let ht_sl_step_spec =
 `!db i a l il h q f.
    ht_get db i a l /\ ALL (\p. ht_replacement (SND p) (FST p)) il /\
    ALL (\t. ht_wt t /\ typeof t = Bool) h /\ ht_wt q /\ typeof q = Bool /\
    PAIRWISE (\x y. ~(x = y)) (ht_hcodes f h) /\
    ht_lreplace (ht_simage il) (ht_localize l []) = ht_localize q [] /\
    set_of_list (MAP (ht_lreplace (ht_simage il)) (ht_local_list a)) =
    set_of_list (ht_local_list h) ==>
    ht_set_step (HInst i il) db (h,q)`;;

let HT_SL_STEP = prove
 (ht_sl_step_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM HT_PROJECTED;ht_projected;ht_emit_claim;
     HT_SL_MAP;HT_SIMAGE;HT_LOCAL_VSUBST;ht_image;ALL] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:term list`;`l:term`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[HT_HCODES_DISTINCT]);;

let ht_sclaim_step_spec =
 `!pc stack ctx slots cache base masks nodes named types p il roots a b x y ra db i u l h q f.
    ht_get db i u l /\ ALL (\p. ht_replacement (SND p) (FST p)) il /\
    ALL (\t. ht_wt t /\ typeof t = Bool) h /\ ht_wt q /\ typeof q = Bool /\
    PAIRWISE (\x y. ~(x = y)) (ht_hcodes f h) /\
    ht_cv_list roots a x (ht_local_list u) /\ ht_cv_list roots b y (ht_local_list h) /\
    roots x (ht_localize l []) /\ roots y (ht_localize q []) ==>
    ensures x86
     (\s. ht_sl_env pc stack ctx slots cache base nodes p (HActS masks named types il) roots s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          ht_sl_regs a b x y s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\
            ht_set_step (HInst i il) db (h,q)))
     (ht_sc_post stack 3145808)`;;

let HT_SCLAIM_STEP = prove
 (ht_sclaim_step_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let args = map (vsubst [`HActS masks named types il`,`act:ht_action`]) ht_cv_args in
  MP_TAC(SPECL (args @ [`a:int64`;`b:int64`;`x:int64`;`y:int64`;`ra:int64`;
    `ht_local_list u`;`ht_local_list h`;`ht_localize l []`;`ht_localize q []`]) HT_SCLAIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ht_act_image] THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN MATCH_MP_TAC HT_SL_STEP THEN
  MAP_EVERY EXISTS_TAC [`u:term list`;`l:term`;`f:ht_local->int64`] THEN ASM_REWRITE_TAC[]);;
