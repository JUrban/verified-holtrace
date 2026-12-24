(* An A equation stands alone. For D the right argument must also
   match the predicate's argument on the left of the outer equation. *)
needs "../../proof/bijcore.ml";;

let ht_bijlaw_mc = define_assert_from_elf "ht_bijlaw_mc" "../bijlaw.o"
 (map (dest_small_numeral o rand) (dest_list(rhs(concl ht_equation_mc)))
  @ [0x48;0x85;0xc9;0x74;0x08;0x4c;0x39;0xc9;0x74;0x03;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bijcore_mc))));;

let HT_BIJLAW_EXEC = X86_MK_EXEC_RULE ht_bijlaw_mc;;
let HT_BW_EQ_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_bijlaw_mc ht_equation_mc 0;;
let HT_BW_CORE_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_bijlaw_mc ht_bijcore_mc 132;;

let ht_bw_frame = new_definition
 `ht_bw_frame = MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_BW_KEEP = prove
 (`!s t. ht_bw_frame s t ==> ht_dh_post s t /\ read R8 t = read R8 s /\ read R9 t = read R9 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\ read R11 t = read R11 s`,
  REWRITE_TAC[ht_bw_frame;ht_dh_post;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_BW_GATE = prove
 (`!pc stack ra refid j. ensures x86
     (\s. bytes_loaded s (word pc) ht_bijlaw_mc /\ read RIP s = word(pc+119) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RCX s = refid /\ read R9 s = j)
     (\s. (read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0) \/
          read RIP s = word(pc+132) /\ read RSP s = stack /\ (refid = word 0 \/ refid = j))
     ht_bw_frame`,
  let test n cond =
    RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0]) THEN
    ASM_CASES_TAC cond THEN
    FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_BIJLAW_EXEC [n] in
  REWRITE_TAC[ht_bw_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_BIJLAW_EXEC [1] THEN test 2 `refid:int64 = word 0` THENL
   [ALL_TAC;X86_STEPS_TAC HT_BIJLAW_EXEC [3] THEN test 4 `refid:int64 = j` THENL
     [ALL_TAC;X86_STEPS_TAC HT_BIJLAW_EXEC [5;6]]] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_BW_SITE = prove
 (`!pc stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs s t.
    ht_bc_site pc stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs s /\
    ht_dh_post s t ==>
    ht_bc_site pc stack ra ctx nb tb mb names types nodes q w rs f g ft gt p xs t`,
  REWRITE_TAC[ht_bc_site] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [RULE_ASSUM_TAC(REWRITE_RULE[ht_dh_post;ht_claim_regs]) THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC HT_BC_TRANS THEN
    EXISTS_TAC `t:x86state` THEN ASM_SIMP_TAC[HT_BC_RO]]);;

let HT_BW_TYPED = prove
 (`!tm f g ft gt l r var ty.
    ht_wt tm /\ tm = (l === r) /\ r = Var (ht_user var) ty /\
    l = Comb (Var (ht_const f) ft) (Comb (Var (ht_const g) gt) r)
    ==> ty = codomain ft`,
  MESON_TAC[HT_DEFEQ_TYPE;typeof]);;
