(* The outer binary checker needs only the System V nonvolatile integer
   registers and the bytes outside the write ranges. Each small routine
   keeps a stronger exact MAYCHANGE statement for local reasoning. *)
needs "../../proof/bin_abs_parts.ml";;

let ht_bin_preserve = new_definition
 `ht_bin_preserve writes s t <=>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    (!a n. ALL (nonoverlapping (a,n)) writes ==>
       read (memory :> bytes(a,n)) t = read (memory :> bytes(a,n)) s)`;;

let HT_BIN_PRESERVE_JOIN = prove
 (`!w s t u. ht_bin_preserve w s t /\ ht_bin_preserve w t u
             ==> ht_bin_preserve w s u`,
  REWRITE_TAC[ht_bin_preserve] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_BIN_PRESERVE_APPEND = prove
 (`!w v s t u. ht_bin_preserve w s t /\ ht_bin_preserve v t u
              ==> ht_bin_preserve (APPEND w v) s u`,
  REWRITE_TAC[ht_bin_preserve;ALL_APPEND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

let HT_BIN_PRESERVE_MORE = prove
 (`!w v s t. ht_bin_preserve w s t /\ (!r. ALL (nonoverlapping r) v ==> ALL (nonoverlapping r) w)
             ==> ht_bin_preserve v s t`,
  REWRITE_TAC[ht_bin_preserve] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_BIN_PRESERVE_NIL = prove
 (`!s t. ht_bin_preserve [] s t ==> read memory t = read memory s`,
  REWRITE_TAC[ht_bin_preserve;ALL;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`x:int64`;`1`]) THEN REWRITE_TAC[READ_BYTES_1;VAL_EQ]);;

let HT_BIN_PRESERVE_ZERO = prove
 (`!w s t. ht_bin_preserve [] s t ==> ht_bin_preserve w s t`,
  REWRITE_TAC[ht_bin_preserve;ALL] THEN SIMP_TAC[]);;

let HT_BIN_PRESERVE_STEP = prove
 (`!w s t u. ht_bin_preserve w s t /\ ht_bin_preserve [] t u ==> ht_bin_preserve w s u`,
  MESON_TAC[HT_BIN_PRESERVE_ZERO;HT_BIN_PRESERVE_JOIN]);;

let HT_BIN_PRESERVE_PRE = prove
 (`!w s t u. ht_bin_preserve [] s t /\ ht_bin_preserve w t u ==> ht_bin_preserve w s u`,
  MESON_TAC[HT_BIN_PRESERVE_ZERO;HT_BIN_PRESERVE_JOIN]);;

let HT_BIN_PRESERVE_TAC =
  REWRITE_TAC[ht_bin_preserve;ht_bin_index;ht_bin_slot;ADD_CLAUSES;ALL;
              SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT STRIP_TAC THEN
  W(fun (asl,_) ->
    let ths = map snd asl in
    CONV_TAC(LAND_CONV(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
      (NONOVERLAPPING_DRIVERS ths,FILTER_CANONIZE_ASSUMPTIONS ths)))) THEN REFL_TAC;;

let ht_bin_preserve_rule th ws =
  let ensures_tm = concl(SPEC_ALL th) in
  let frame = rand(if is_imp ensures_tm then rand ensures_tm else ensures_tm) in
  GEN_ALL(prove(vsubst [frame,`frame:x86state->x86state->bool`;
      ws,`writes:(int64#num)list`]
     `!s t. frame s t ==> ht_bin_preserve writes s t`, HT_BIN_PRESERVE_TAC));;

let HT_BIN_GUARD_KEEP = ht_bin_preserve_rule HT_BIN_GUARD_RAW `[]:(int64#num)list`;;
let HT_BIN_TEST_KEEP = ht_bin_preserve_rule HT_BIN_ABS_TEST `[]:(int64#num)list`;;
let HT_BIN_BACK_KEEP = ht_bin_preserve_rule HT_BIN_ABS_BACK `[]:(int64#num)list`;;
let HT_BIN_CALL_KEEP = ht_bin_preserve_rule HT_BIN_ABS_CALL
 `[word_sub stack (word 32):int64,32]`;;
let HT_BIN_WRITE_KEEP = ht_bin_preserve_rule HT_BIN_ABS_WRITE
 `[ht_bin_index nt z,4;ht_bin_slot nodes z 0,16]`;;
let HT_BIN_APPLY_KEEP = ht_bin_preserve_rule HT_BIN_APPLY
 `[ht_bin_index nt z,4;ht_bin_slot nodes z 0,16]`;;

let HT_BIN_SEEK_KEEP = prove
 (`!work s t. ht_seek_frame work s t ==> ht_bin_preserve [work,536870912] s t`,
  REWRITE_TAC[ht_bin_preserve;ht_seek_frame;ALL] THEN SIMP_TAC[]);;
