(* ABS uses the two literal lambda keys on the named DAG. *)
needs "../outer-proof/equations.ml";;
needs "../outer-proof/rb_terms.ml";;
needs "../outer-proof/free_run.ml";;

let ht_absmatch_mc = define_assert_from_elf "ht_absmatch_mc" "../absmatch.o"
 ([0x41;0xba;0x03;0x00;0x00;0x00;0x49;0xc1;0xe2;0x1f;0x49;0x01;
   0xca;0x49;0xc1;0xe2;0x1f;0x4d;0x01;0xd0;0x4d;0x01;0xd1;0x49;
   0xff;0xce;0x49;0xc1;0xe6;0x04;0x4e;0x39;0x04;0x32;0x75;0x0d;
   0x49;0xff;0xcf;0x49;0xc1;0xe7;0x04;0x4e;0x39;0x0c;0x3a;0x74;
   0x03;0x31;0xc0;0xc3]);;

let HT_ABSMATCH_EXEC = X86_MK_EXEC_RULE ht_absmatch_mc;;

let ht_absmatch_frame = new_definition
 `ht_absmatch_frame =
    MAYCHANGE [RIP;RSP;RAX;R8;R9;R10;R14;R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_absmatch_spec =
 `!pc stack ra mb binder a b l r x y.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_absmatch_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDX s = mb /\ read RCX s = binder /\ read R8 s = a /\ read R9 s = b /\
          read R14 s = l /\ read R15 s = r /\
          read (memory :> bytes64 (ht_key_addr mb l)) s = x /\
          read (memory :> bytes64 (ht_key_addr mb r)) s = y)
     (\s. if x = ht_abs_word binder a /\ y = ht_abs_word binder b then
              read RIP s = word(pc+52) /\ read RSP s = stack
          else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_absmatch_frame`;;

let HT_ABSMATCH = prove
 (ht_absmatch_spec,
  REWRITE_TAC[ht_absmatch_frame;ht_key_addr;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  let form = prove (`!u v. word_add u (word_shl (word_add (word 6442450944) v) 31) = ht_abs_word v u`,
    REWRITE_TAC[ht_abs_word] THEN CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC WORD_RULE) in
  let branch eq n =
    RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;form]) THEN
    ASM_CASES_TAC eq THEN
    FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_ABSMATCH_EXEC [n] in
  X86_STEPS_TAC HT_ABSMATCH_EXEC (1--9) THEN branch `x = ht_abs_word binder a` 10 THENL
   [X86_STEPS_TAC HT_ABSMATCH_EXEC (11--13) THEN branch `y = ht_abs_word binder b` 14 THENL
     [ALL_TAC;X86_STEPS_TAC HT_ABSMATCH_EXEC [15;16]];
    X86_STEPS_TAC HT_ABSMATCH_EXEC [11;12]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_ABSMATCH_FRAME = prove
 (`!s t. ht_absmatch_frame s t ==> read memory t = read memory s /\
    ht_claim_regs s t /\ read RDI t = read RDI s`,
  REWRITE_TAC[ht_absmatch_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_ABS_EXACT = prove
 (`!nb tb mb names types nodes s v a x b i j.
    ht_goal_graph nb tb mb names types nodes s /\
    nodes (val b) v /\ nodes (val i) a /\ nodes (val j) x /\
    read (memory :> bytes64 (ht_key_addr mb j)) s = ht_abs_word b i ==>
    ?n ty. x = Abs n ty a /\ v = Var n ty`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    match CONJUNCTS th with
    | [graph;bind;body;lam;key] ->
        let bound h = MATCH_MP HT_VIEW_BOUND (CONJ graph h) in
        let k = MATCH_MP HT_VIEW_KEY (CONJ graph (CONJ lam key)) in
        ACCEPT_TAC(MATCH_MP HT_KEY_LAM (end_itlist CONJ
           [MATCH_MP HT_VIEW_CODES graph;bind;body;k;REFL(rhs(concl key));bound bind;bound body]))
    | _ -> failwith "abstraction"));;

let ht_abs_concludes = new_definition
 `ht_abs_concludes v parent p <=>
    ht_wt p /\ typeof p = Bool /\
    ?n ty a b. v = Var n ty /\ parent = (a === b) /\
               p = (Abs n ty a === Abs n ty b)`;;

let HT_ABS_DIRECT = prove
 (`!db j v a parent h p.
    ht_get db j a parent /\ ht_permitted db (SOME(HAbs v j)) /\
    ht_abs_concludes v parent p /\ ht_emit_claim h p (ht_image a) (ht_localize p []) ==>
    ht_direct (HAbs v j) db h p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_abs_concludes;ht_permitted;ht_direct] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:term list`;`n:string`;`ty:type`;`a':term`;`b:term`] THEN
  REPEAT CONJ_TAC THENL [ASM_MESON_TAC[];ASM_MESON_TAC[];ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `ht_emit_claim h p (ht_image a) (ht_localize p [])` THEN
  ASM_REWRITE_TAC[HT_IMAGE_EQ;HT_LOCAL_BIND;typeof]);;
