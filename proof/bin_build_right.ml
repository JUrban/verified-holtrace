(* The parent's second word is read after the left recursion. The
   logical child, not its particular representation, matters here.
   The leaf catalogue contains no application rows. *)
needs "../../proof/bin_build_unwind.ml";;

let ht_bb_atomic = new_definition
 `ht_bb_atomic leaf <=>
    !i t u v k f. leaf (i:int32) t (u:int32) (v:int32) (k:int32) (f:int64)
                   ==> !a b. ~(t = HAppM a b)`;;

let HT_BB_ARGUMENT = prove
 (`!n p g leaf i u v k f l r.
    ht_bb_atomic leaf /\ ht_bin_shape leaf (ht_bin_child n p g i) i (g i) u v k f /\
    g i = HAppM l r ==> ht_bin_live 1 n p v /\ g v = r`,
  REWRITE_TAC[ht_bb_atomic;ht_bin_shape;ht_bin_child] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[distinctness "ht_plain_tm";injectivity "ht_plain_tm"]);;

let ht_bb_cons x y = list_mk_comb
 (`CONS:(int32#int32)->(int32#int32)list->(int32#int32)list`,
  [mk_pair(x,y);ht_mt_path_arg]);;

let ht_bb_push_at x y =
  REWRITE_TAC[ht_bb_at;LENGTH;ADD1;WORD_ADD] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
  ht_bb_use HT_BB_HOLD_PUSH (ht_bb_args @ [`s:x86state`;ht_bb_t;x;y]);;

let HT_BB_SECOND = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i h x l r s goal.
    ht_bb_atomic leaf /\ D n p g b path s /\ LENGTH path < 134217728 /\
    read RIP s = word(pc+245) /\ read R10 s = word(LENGTH path) /\
    read RCX s = word_zx i /\ read R11 s = word_zx h /\ read RAX s = word_zx (x:int32) /\
    ht_bin_live 1 n p i /\ g i = HAppM l r /\
    (!j t. ht_bin_live 1 n p j /\ g j = r /\
           ht_bb_at pc D n p g b (CONS (ht_bb_ready h,x) path) j t
           ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_bb_spaces THEN ht_bb_first THEN HT_BIN_HAVE HT_BB_ARGUMENT THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`work:int64`;`i:int32`;`h:int32`;`x:int32`;
    ht_bb_used;`v:int32`] HT_BB_RIGHT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN STRIP_TAC THEN FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `v:int32`) THEN
  ht_mt_done_tac THEN ht_bb_push_at `ht_bb_ready h` `x:int32`);;

let HT_BB_NEXT = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i h w x l r s goal.
    ht_bb_atomic leaf /\ ht_bb_done pc D n p g b (CONS (h,w) path) x s /\
    ht_seek_low h = i /\ ~bit 30 h /\ ht_bin_live 1 n p i /\ g i = HAppM l r /\
    (!j t. ht_bin_live 1 n p j /\ g j = r /\
           ht_bb_at pc D n p g b (CONS (ht_bb_ready h,x) path) j t
           ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_use HT_BB_UNWIND (ht_bb_args @ [`h:int32`;`w:int32`;`x:int32`] @ ht_mt_end) THEN
  X_GEN_TAC ht_bb_t THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ht_bb_use HT_BB_SECOND (ht_bb_args @
    [`i:int32`;`h:int32`;`x:int32`;`l:ht_plain_tm`;`r:ht_plain_tm`] @ ht_bb_tail));;

let HT_BB_FIRST = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i head h x v s goal.
    ht_bb_focus nodes D n p g b path i head s /\ LENGTH path < 134217728 /\
    read RIP s = word(pc+124) /\ read RAX s = word_zx (h:int32) /\
    read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = v /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p x /\ ht_seek_low head = x /\
    (!t. ht_bb_at pc D n p g b (CONS (ht_bb_ready h,x) path) v t /\
         ht_bb_result es bits mask g b (g x) (g x) ==> eventually x86 goal t) /\
    (!w t. ht_bb_at pc D n p g b (CONS (h,w) path) x t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_bb_focus] THEN STRIP_TAC THEN
  ht_bb_get "s" THEN ht_bb_spaces THEN
  ht_mt_reg `ht_bin_graph` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bin_graph]) THEN
  MP_TAC (SPECL [`1`;`n:num`;`p:num`;`i:int32`] HT_BIN_LIVE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ht_bb_node "s" `x:int32` `ux:int32` `vx:int32` `kx:int32` `fx:int64` THEN
  ht_mt_reg `ht_mm_mem` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_mm_mem]) THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`ctx:int64`;`work:int64`;`i:int32`;`head:int32`;
    `h:int32`;ht_bb_used;`mask:int64`;`fx:int64`;`v:int32`] HT_BB_LEFT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC ht_bb_t THEN ASM_CASES_TAC `word_and (fx:int64) mask = word 0` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [FIRST_ASSUM (fun th -> let th' = SPEC ht_bb_t th in
      if is_conj(lhand(concl th')) then MATCH_MP_TAC th' else failwith "shortcut") THEN
    CONJ_TAC THENL [ht_bb_push_at `ht_bb_ready h` `x:int32`;
      MATCH_MP_TAC HT_BB_SKIP THEN EXISTS_TAC `fx:int64` THEN ht_mt_done_tac];
    let spare = `read (memory :> bytes32 (ht_match_pair work (word(LENGTH(path:(int32#int32)list))) 4)) t` in
    FIRST_X_ASSUM (MATCH_MP_TAC o SPEC spare) THEN ht_bb_push_at `h:int32` spare THEN REFL_TAC]);;
