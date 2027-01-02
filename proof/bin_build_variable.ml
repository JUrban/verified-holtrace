(* In the unassigned case the identity comparison is mandatory.
   A later use of the same variable must agree with this one. *)
needs "../../proof/bin_build_route.ml";;

let HT_BB_NODE = prove
 (`!es bits table limit leaf n p g nodes nt s i.
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
    ht_bin_live 1 n p i ==>
    val i < 134217728 /\
    ?u v k f. ht_bin_node nodes nt i u v k f s /\ val k < limit /\
              ht_pgood es (g i) (table k) /\ ht_bin_filter bits (g i) f /\
              ht_bin_shape leaf (ht_bin_child n p g i) i (g i) u v k f`,
  REWRITE_TAC[ht_bin_graph;ht_bin_rows;ht_bin_term] THEN MESON_TAC[HT_BIN_LIVE]);;

let HT_BB_ASSIGNED = prove
 (`!es bits mask live g b i.
    ht_mb_valid es bits mask live g b /\ ~(ht_mb_map b i = word 0) ==>
    live (ht_mb_map b i) /\ ht_bb_result es bits mask g b (g i) (g (ht_mb_map b i))`,
  MESON_TAC[HT_BB_VALUE;ht_mb_valid]);;

let ht_bb_node who id u v k f =
  FIRST_ASSUM(fun th ->
    let graph = MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_BB_NODE) th in
    if not (vfree_in (ht_bb_in who) (concl th)) then failwith "graph" else
    FIRST_ASSUM (fun live ->
      let row = MP (SPEC id graph) live in
      STRIP_ASSUME_TAC(CONJUNCT1 row) THEN
      MP_TAC(CONJUNCT2 row))) THEN
  DISCH_THEN(X_CHOOSE_THEN u (X_CHOOSE_THEN v (X_CHOOSE_THEN k
    (X_CHOOSE_THEN f (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_node])))));;

let ht_bb_first =
  ht_bb_node "s" `i:int32` `u:int32` `v:int32` `k:int32` `f:int64`;;

let ht_bb_t = `t:x86state`;;
let ht_bb_goal = `goal:x86state->bool`;;
let ht_bb_tail = [ht_bb_t;ht_bb_goal];;
let ht_bb_ask_tac j =
  ht_bb_use HT_BB_MATCHED (ht_bb_args @ [`i:int32`;j] @ ht_bb_tail @ [`(table:int32->ht_plain_type) k`]);;

let HT_BB_VARIABLE = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i (head:int32) s goal.
    D n p g b path s /\ read R10 s = word(LENGTH path) /\ read RIP s = word(pc+537) /\
    read RCX s = word_zx i /\ read R12 s = word_zx head /\ ht_bin_live 1 n p i /\
    ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_bb_first THEN
  ht_mt_reg `ht_mm_mem` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mm_mem]) THEN
  SUBGOAL_THEN `ht_mm_cell ctx st (ht_mb_map b) i s` MP_TAC THENL
   [ASM_SIMP_TAC[];REWRITE_TAC[ht_mm_cell] THEN STRIP_TAC] THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`ctx:int64`;`i:int32`;`head:int32`;`st:int32`;
    `read (memory :> bytes32 (ht_mm_slot ctx i 0)) s`;
    `read (memory :> bytes32 (ht_mm_slot ctx i 4)) s`;ht_bb_used] HT_BB_VAR) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `word_ushr (head:int32) 29 = word 1` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;STRIP_TAC THEN ht_bb_read "s" THEN ht_bb_get "t" THEN ht_bb_bad_tac] THEN
  ASM_CASES_TAC `ht_mb_map b i = word 0` THEN ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  ht_bb_read "s" THENL
   [ht_bb_ask_tac `i:int32`;
    HT_BIN_HAVE HT_BB_ASSIGNED THEN
    ht_bb_answer_tac (ht_bb_np @ ht_bb_gb @ [`ht_mb_map b i`;ht_bb_t])]);;
