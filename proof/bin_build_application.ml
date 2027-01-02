(* Combine the two inductions. The first result stays correct while
   building the second child extends both the graph and the book. *)
needs "../../proof/bin_build_body.ml";;

let ht_bb_recur name args =
  USE_THEN name (fun th -> MATCH_MP_TAC(SPECL args (REWRITE_RULE[ht_bb_walk] th))) THEN
  ht_mt_done_tac;;

let ht_bb_after_args =
 [`n':num`;`p':num`;`g':int32->ht_plain_tm`;`c:ht_match_book`];;

let ht_bb_answer_start j =
  REWRITE_TAC[ht_bb_answer] THEN
  MAP_EVERY X_GEN_TAC (ht_bb_after_args @ [j;ht_bb_t]) THEN STRIP_TAC;;

let ht_bb_low i =
  FIRST_ASSUM(fun th ->
    let row = MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_BIN_LIVE) th in
    FIRST_ASSUM (fun live -> ASSUME_TAC(CONJUNCT2 (MP (SPEC i row) live))));;

let ht_bb_tagged =
  MP_TAC (SPECL [`i:int32`;`buf:int64`] HT_BB_TAG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let HT_BB_KEEP_RESULT = prove
 (`!es bits mask n p g b n' p' g' c x l.
    ht_mb_valid es bits mask (ht_bin_live 1 n p) g b /\
    ht_bb_growth (ht_bin_live 1 n p) g (ht_bin_live 1 n' p') g' /\ ht_mb_extends b c /\
    ht_bin_live 1 n p x /\ ht_bb_result es bits mask g b l (g x)
    ==> ht_bin_live 1 n' p' x /\ ht_bb_result es bits mask g' c l (g' x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_bin_live 1 n' p' x /\ (g':int32->ht_plain_tm) x = g x`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ht_bb_growth];ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_BB_LATER THEN
  MAP_EVERY EXISTS_TAC [`ht_bin_live 1 n p`;`g:int32->ht_plain_tm`;`b:ht_match_book`;`ht_bin_live 1 n' p'`] THEN
  ht_mt_done_tac);;

let ht_bb_old id =
  ht_mt_reg `ht_bb_growth` (fun th ->
    let row = SPEC id (REWRITE_RULE[ht_bb_growth] th) in
    FIRST_ASSUM (fun live -> STRIP_ASSUME_TAC (MP row live)));;

let ht_bb_parent_args i h x y tm =
   ht_bb_after_args @ [ht_mt_path_arg;i;h;x;y;tm] @ ht_bb_tail;;

let ht_bb_tag_arg = `ht_bb_tag i buf`;;
let ht_bb_ready_arg = `ht_bb_ready (ht_bb_tag i buf)`;;
let ht_bb_close_arg = `ht_bb_close (ht_bb_tag i buf)`;;

let HT_BB_AFTER_LEFT = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i buf x j l r s goal.
    ht_bb_walk pc D K es bits mask r /\
    ht_bb_at pc D n p g b (CONS (ht_bb_ready (ht_bb_tag i buf),x) path) j s /\
    ht_bin_live 1 n p i /\ g i = HAppM l r /\
    ht_bin_live 1 n p x /\ ht_bb_result es bits mask g b l (g x) /\
    ht_bin_live 1 n p j /\ g j = r /\
    ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "right") STRIP_ASSUME_TAC) THEN
  ht_mt_reg `ht_bb_at` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bb_at]) THEN
  ht_bb_get "s" THEN ht_bb_parent_bound THEN ht_bb_tagged THEN
  ht_bb_recur "right" (ht_bb_np @ ht_bb_gb @
    [ht_bb_cons ht_bb_ready_arg `x:int32`;`j:int32`] @ ht_mt_end) THEN
  ht_bb_answer_start `y:int32` THEN ht_bb_old `i:int32` THEN
  HT_BIN_HAVE HT_BB_KEEP_RESULT THEN
  ht_bb_use HT_BB_RETURN_ROW (ht_bb_parent_args `i:int32` ht_bb_ready_arg `x:int32` `y:int32`
    `HAppM ((g':int32->ht_plain_tm) x) (g' y)`) THENL
   [ASM_REWRITE_TAC[ht_bb_pair];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BB_APP THEN ASM_REWRITE_TAC[];
    ONCE_ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BB_REBASE THEN
    MAP_EVERY EXISTS_TAC (ht_bb_np @ ht_bb_gb) THEN ht_mt_done_tac]);;

let HT_BB_APP_BOTH = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i buf w j l r s goal.
    ht_bb_walk pc D K es bits mask l /\ ht_bb_walk pc D K es bits mask r /\
    ht_bb_atomic leaf /\ ht_bb_at pc D n p g b (CONS (ht_bb_tag i buf,w) path) j s /\
    ht_bin_live 1 n p i /\ g i = HAppM l r /\ ht_bin_live 1 n p j /\ g j = l /\
    ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "left") STRIP_ASSUME_TAC) THEN
  ht_mt_reg `ht_bb_at` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bb_at]) THEN
  ht_bb_get "s" THEN ht_bb_parent_bound THEN ht_bb_tagged THEN
  ht_bb_recur "left" (ht_bb_np @ ht_bb_gb @
    [ht_bb_cons ht_bb_tag_arg `w:int32`;`j:int32`] @ ht_mt_end) THEN
  ht_bb_answer_start `x:int32` THEN ht_bb_old `i:int32` THEN
  ht_bb_use HT_BB_NEXT (ht_bb_after_args @ [ht_mt_path_arg;`i:int32`;ht_bb_tag_arg;
     `w:int32`;`x:int32`;`l:ht_plain_tm`;`r:ht_plain_tm`] @ ht_bb_tail) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:int32`;`u:x86state`] THEN STRIP_TAC THEN
  ht_bb_use HT_BB_AFTER_LEFT (ht_bb_after_args @ [ht_mt_path_arg;`i:int32`;`buf:int64`;
    `x:int32`;`v:int32`;`l:ht_plain_tm`;`r:ht_plain_tm`;`u:x86state`;ht_bb_goal]) THENL
   [ASM_REWRITE_TAC[];
    ONCE_ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BB_REBASE THEN
    MAP_EVERY EXISTS_TAC (ht_bb_np @ ht_bb_gb) THEN ht_mt_done_tac]);;

let HT_BB_APPLICATION = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i buf head x v s goal.
    ht_bb_walk pc D K es bits mask (g x) /\ ht_bb_walk pc D K es bits mask (g v) /\
    ht_bb_atomic leaf /\ ht_bb_focus nodes D n p g b path i head s /\ LENGTH path < 134217728 /\
    read RIP s = word(pc+124) /\ read RAX s = word_zx (ht_bb_tag i buf) /\
    read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = v /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p x /\ ht_bin_live 1 n p v /\
    ht_seek_low head = x /\ g i = HAppM (g x) (g v) /\
    ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_use HT_BB_FIRST (ht_bb_focus_args @ [ht_bb_tag_arg;`x:int32`;`v:int32`] @ ht_mt_end) THENL
   [X_GEN_TAC ht_bb_t THEN STRIP_TAC THEN
    ht_bb_use HT_BB_AFTER_LEFT (ht_bb_args @ [`i:int32`;`buf:int64`;`x:int32`;`v:int32`;
       `(g:int32->ht_plain_tm) x`;`(g:int32->ht_plain_tm) v`] @ ht_bb_tail) THEN REFL_TAC;
    MAP_EVERY X_GEN_TAC [`w:int32`;ht_bb_t] THEN DISCH_TAC THEN
    ht_bb_use HT_BB_APP_BOTH (ht_bb_args @ [`i:int32`;`buf:int64`;`w:int32`;`x:int32`;
       `(g:int32->ht_plain_tm) x`;`(g:int32->ht_plain_tm) v`] @ ht_bb_tail) THEN REFL_TAC]);;
