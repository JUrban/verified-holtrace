(* The body induction can extend the book further. In particular it
   preserves the entry recording this binder for the final capture test. *)
needs "../../proof/bin_build_application.ml";;

let HT_BB_PASSED = prove
 (`!b x f c. ht_mb_extends (ht_mb_pass b x f) c ==>
             ht_mb_extends b c /\ MEM x (ht_mb_passed c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_MB_EXTENDS];
    FIRST_X_ASSUM (MP_TAC o el 1 o CONJUNCTS o REWRITE_RULE[ht_mb_extends]) THEN
    REWRITE_TAC[ht_mb_pass;ht_mb_passed;MEM] THEN MESON_TAC[]]);;

let HT_BB_ABSTRACTION = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i buf head x v name a s goal.
    ht_bb_walk pc D K es bits mask (g v) /\
    ht_bb_focus nodes D n p g b path i head s /\ LENGTH path < 134217728 /\
    read RIP s = word(pc+455) /\ read RAX s = word_zx (ht_bb_tag i buf) /\
    read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = v /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p x /\ ht_bin_live 1 n p v /\
    ht_seek_low head = x /\ g x = HVarM (ht_user name) a /\ g i = HAbsM (ht_user name) a (g v) /\
    ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "body") STRIP_ASSUME_TAC) THEN
  ht_mt_reg `ht_bb_focus` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bb_focus]) THEN
  ht_bb_get "s" THEN ht_bb_parent_bound THEN ht_bb_tagged THEN
  ht_bb_use HT_BB_BINDER (ht_bb_focus_args @ [ht_bb_tag_arg;`x:int32`;`v:int32`;
    `name:string`;`a:ht_plain_type`] @ ht_mt_end) THEN
  MAP_EVERY X_GEN_TAC [`f:int64`;`u:x86state`] THEN DISCH_TAC THEN
  ht_bb_recur "body" (ht_bb_np @ [`g:int32->ht_plain_tm`;`ht_mb_pass b x f`;
    ht_bb_cons ht_bb_close_arg `x:int32`;`v:int32`;`u:x86state`;ht_bb_goal]) THENL
   [REFL_TAC;ALL_TAC] THEN
  ht_bb_answer_start `y:int32` THEN ht_bb_old `i:int32` THEN ht_bb_old `x:int32` THEN
  HT_BIN_HAVE HT_BB_PASSED THEN
  ht_bb_use HT_BB_RETURN_ROW (ht_bb_parent_args `i:int32` ht_bb_close_arg `x:int32` `y:int32`
    `HAbsM (ht_user name) a ((g':int32->ht_plain_tm) y)`) THENL
   [ASM_REWRITE_TAC[ht_bb_pair] THEN MESON_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BB_ABS THEN EXISTS_TAC `x:int32` THEN ASM_REWRITE_TAC[];
    ONCE_ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BB_REBASE THEN
    MAP_EVERY EXISTS_TAC (ht_bb_np @ ht_bb_gb) THEN ht_mt_done_tac]);;

let HT_BB_BRANCH = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i head s goal.
    ht_bb_focus nodes D n p g b path i head s /\ read RIP s = word(pc+97) /\
    ht_bin_live 1 n p i /\ ht_bb_bad pc K goal /\
    (!buf t. ht_bb_focus nodes D n p g b path i head t /\ LENGTH path < 134217728 /\
             read RIP t = word(pc+(if bit 31 head then 455 else 124)) /\
             read RAX t = word_zx (ht_bb_tag i buf) ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_reg `ht_bb_focus` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_focus]) THEN
  ht_bb_get "s" THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`i:int32`;`head:int32`;ht_bb_used;`read RAX s`] HT_BB_ROOM) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_CASES_TAC `LENGTH(path:(int32#int32)list) < 134217728` THEN
  ASM_SIMP_TAC[HT_MT_DEPTH] THENL [ALL_TAC;ht_bb_fail_read] THEN
  STRIP_TAC THEN ht_bb_read "s" THEN
  FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `read RAX s`) THEN
  ASM_REWRITE_TAC[ht_bb_focus] THEN ht_bb_header);;
