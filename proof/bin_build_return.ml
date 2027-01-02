(* The external result cases. Zero has only a frame guarantee. A
   nonzero single word points to a well-typed term in the larger graph. *)
needs "../../proof/bin_build_resume.ml";;

let ht_bb_rejected = new_definition
 `ht_bb_rejected stack ra nodes nt ctx ctl work ws e goal <=>
    !t. ht_bb_caller stack nodes nt ctx ctl work ws e t /\ ht_bb_exit stack ra (word 0) t
        ==> eventually x86 goal t`;;

let ht_bb_built = new_definition
 `ht_bb_built stack ra E es bits mask n p g b i goal <=>
    !n' p' h c j t.
       E n' p' h c ([]:(int32#int32)list) t /\ ht_bb_exit stack ra (word_zx j) t /\
       ht_bb_growth (ht_bin_live 1 n p) g (ht_bin_live 1 n' p') h /\ ht_mb_extends b c /\
       ht_bin_live 1 n' p' j /\ ht_bb_result es bits mask h c (g i) (h j)
       ==> eventually x86 goal t`;;

let HT_BB_REJECT = prove
 (`!pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var ws e K D E.
    ht_bb_link pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
               ws e K D E ==>
    !goal. ht_bb_rejected stack ra nodes nt ctx ctl work ws e goal ==> ht_bb_bad pc K goal`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ht_bb_bad] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  ht_bb_link_info THEN ht_bb_spaces THEN
  ht_mt_reg `ht_bb_context` (fun th ->
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP (el 1 (CONJUNCTS(REWRITE_RULE[ht_bb_context] th))))) THEN
  HT_BIN_CHAIN_TAC (SPEC `pc:num` HT_BB_FAIL) THENL [ht_mt_done_tac;ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN STRIP_TAC THEN HT_BIN_HAVE HT_BB_READ_KEEP THEN
  SUBGOAL_THEN `K (t:x86state):bool` ASSUME_TAC THENL
   [ht_bb_transfer ht_bb_ws_empty;ALL_TAC] THEN
  ht_mt_reg `ht_bb_link` (fun th ->
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_inner] o
      MP (fst(EQ_IMP_RULE(AP_THM (el 1 (CONJUNCTS(REWRITE_RULE[ht_bb_link] th))) ht_bb_t))))) THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`stack:int64`;`ra:int64`;`read R12 e`;`read R13 e`;
    `read R14 e`;`word 0:int64`] (REWRITE_RULE[GSYM ht_bb_leave_frame] HT_BB_LEAVE)) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN HT_BIN_HAVE HT_BB_OUT THEN
  ht_mt_reg `ht_bb_rejected` (MATCH_MP_TAC o REWRITE_RULE[ht_bb_rejected]) THEN
  ASM_REWRITE_TAC[ht_bb_exit]);;

let ht_bb_nil = `[]:(int32#int32)list`;;

let HT_BB_ACCEPT = prove
 (`!pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var ws e K D E.
    ht_bb_link pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
               ws e K D E ==>
    !n p g b i goal. ht_bb_built stack ra E es bits mask n p g b i goal ==>
      ht_bb_answer pc D es bits mask n p g b [] (g i) goal`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ht_bb_answer;ht_bb_done;LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_link_info THEN ht_bb_get "t" THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`word_zx (j:int32):int64`] HT_BB_FINISH) THENL
   [ht_mt_done_tac;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN ht_bb_read "t" THEN
  let args = [`n':num`;`p':num`;`h:int32->ht_plain_tm`;`c:ht_match_book`] in
  ht_bb_link_use HT_BB_RESTORE
    (args @ [ht_bb_nil;`word_zx (j:int32):int64`;`u:x86state`;ht_bb_goal]) THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  ht_mt_reg `ht_bb_built` (fun th -> MATCH_MP_TAC(SPECL (args @ [`j:int32`;`v:x86state`])
      (REWRITE_RULE[ht_bb_built] th))) THEN ht_mt_done_tac);;

let HT_BB_EXECUTE = prove
 (`!pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var ws e K D E.
    ht_bb_link pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
               ws e K D E ==>
    !n p g b i s goal.
    ht_bb_atomic leaf /\ ht_bin_live 1 n p i /\
    E n p g b [] s /\ ht_bb_entry pc stack ra nodes nt ctx ctl work i s /\
    ht_bb_service pc stack ra nodes nt ctx ctl work E bits mask goal /\
    ht_bb_rejected stack ra nodes nt ctx ctl work ws e goal /\
    ht_bb_built stack ra E es bits mask n p g b i goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ht_bb_link_info THEN
  let args = ht_bb_np @ ht_bb_gb @ [ht_bb_nil;`i:int32`] in
  ht_bb_link_use HT_BB_INVOKE (args @ ht_mt_end) THEN
  X_GEN_TAC ht_bb_t THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ht_bb_get "t" THEN ht_bb_parent_bound THEN
  HT_BIN_HAVE HT_SEEK_PLAIN THEN HT_BIN_HAVE HT_BB_SERVICE THEN
  HT_BIN_HAVE HT_BB_REJECT THEN HT_BIN_HAVE HT_BB_ACCEPT THEN
  ht_mt_reg `ht_bb_env` (fun th ->
    let walk = MATCH_MP (MATCH_MP HT_BB_WALK th) (ASSUME `ht_bb_atomic leaf`) in
    MATCH_MP_TAC(SPECL (args @ ht_bb_tail)
      (REWRITE_RULE[ht_bb_walk] (SPEC `(g:int32->ht_plain_tm) i` walk)))) THEN
  ht_mt_done_tac THEN TRY REFL_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[COND_CLAUSES] o
   REWRITE_RULE[ASSUME `~bit 31 (i:int32)`]) THEN
  ASM_REWRITE_TAC[ht_bb_at;LENGTH] THEN ASM_MESON_TAC[]);;
