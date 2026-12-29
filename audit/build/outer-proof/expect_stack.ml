(* The top child is at the highest occupied index. A write to the
   next free cell preserves the entire pending suffix. *)
needs "../outer-proof/expect_check.ml";;
needs "../outer-proof/protect.ml";;

let ht_ex_stack = new_recursive_definition list_RECURSION
 `(ht_ex_stack w [] s <=> T) /\
  (ht_ex_stack w (CONS p ps) s <=>
    read (memory :> bytes64 (ht_cell w (LENGTH ps))) s = ht_ex_word p /\ ht_ex_stack w ps s)`;;

let HT_EX_STACK_KEEP = prove
 (`!w ps s t. ht_ex_stack w ps s /\
    (!i. i < LENGTH ps ==> read (memory :> bytes64 (ht_cell w i)) t =
                        read (memory :> bytes64 (ht_cell w i)) s)
    ==> ht_ex_stack w ps t`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_ex_stack;LENGTH] THEN ASM_MESON_TAC[LT]);;

let HT_EX_STACK_MEM = prove
 (`!w ps s t. read memory t = read memory s /\ ht_ex_stack w ps s ==> ht_ex_stack w ps t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_EX_STACK_KEEP THEN EXISTS_TAC `s:x86state` THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

let HT_EX_PUSH_KEEP = prove
 (`!w n s t. n < 393216 /\ ht_ex_push_frame w n s t ==>
    read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read RAX t = read RAX s /\ read RDX t = read RDX s /\ read RDI t = read RDI s /\
    read RSP t = read RSP s /\ read RSI t = read RSI s /\ read R11 t = read R11 s /\
    read R15 t = read R15 s /\ ht_protected [(w,3145728)] s t /\
    (!i. i < n ==> read (memory :> bytes64 (ht_cell w i)) t =
                 read (memory :> bytes64 (ht_cell w i)) s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ht_ex_push_frame;ht_protected;ALL;ht_cell] THEN
  REWRITE_TAC[SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT STRIP_TAC THEN
  W(fun (asl,_) ->
    let ths = map snd asl in
    CONV_TAC(LAND_CONV(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
      (NONOVERLAPPING_DRIVERS ths,FILTER_CANONIZE_ASSUMPTIONS ths)))) THEN REFL_TAC);;

let HT_EX_POP_KEEP = prove
 (`!s t. ht_ex_pop_frame s t ==>
    read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read RDI t = read RDI s /\ read RSP t = read RSP s /\ read RSI t = read RSI s /\
    read R11 t = read R11 s /\ read R15 t = read R15 s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_ex_pop_frame;SOME_FLAGS] THEN HT_READ_FRAME_TAC);;

let HT_EX_REF_BOUND = prove
 (`!names types nodes d i xs. ht_ex_ref names types nodes (d,i) xs ==>
                           d < 2 EXP 32 /\ val i < 2 EXP 32`,
  REWRITE_TAC[ht_ex_ref] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let ht_ex_fits = new_definition
 `ht_ex_fits p <=> FST p < 2 EXP 32 /\ val(SND p:int64) < 2 EXP 32`;;

let HT_EX_FITS = prove
 (`!names types nodes ps xs. ht_ex_refs names types nodes ps xs ==> ALL ht_ex_fits ps`,
  REPEAT GEN_TAC THEN SPEC_TAC(`xs:num list`,`xs:num list`) THEN
  SPEC_TAC(`ps:(num#int64)list`,`ps:(num#int64)list`) THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL;ht_ex_refs] THEN
  STRUCT_CASES_TAC (ISPEC `h:num#int64` (cases "prod")) THEN
  REWRITE_TAC[ht_ex_fits;FST;SND] THEN ASM_MESON_TAC[HT_EX_REF_BOUND]);;
