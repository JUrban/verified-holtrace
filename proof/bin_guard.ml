(* The exact prefix before ht_bin_apply. Fail without dereferencing any
   input index, or enter the body with two live children and a fresh slot. *)
needs "../../proof/bin_insert.ml";;

let ht_bin_guard_mc = define_assert_from_elf "ht_bin_guard_mc" "../bin_guard.o"
 [0x4d;0x89;0xca;0x49;0xc1;0xea;0x20;0x45;0x85;0xc0;0x79;0x31;
  0x41;0x81;0xe0;0xff;0xff;0xff;0x7f;0x45;0x89;0xd1;0x41;0x81;
  0xf9;0xc0;0xff;0xff;0x07;0x73;0x1b;0x81;0xf9;0x00;0x00;0x40;
  0x00;0x72;0x13;0x44;0x39;0xc9;0x73;0x0e;0x41;0x81;0xf8;0x00;
  0x00;0x40;0x00;0x72;0x05;0x45;0x39;0xc8;0x72;0x39;0x31;0xc0;
  0xc3;0x45;0x89;0xc9;0x41;0x81;0xf9;0xc0;0xff;0x3f;0x00;0x73;
  0xf1;0x85;0xc9;0x74;0xed;0x45;0x85;0xc0;0x74;0xe8;0x44;0x89;
  0xc8;0x81;0xf9;0x00;0x00;0x40;0x00;0x41;0x0f;0x43;0xc2;0x39;
  0xc1;0x73;0xd7;0x41;0x81;0xf8;0x00;0x00;0x40;0x00;0x45;0x0f;
  0x42;0xd1;0x45;0x39;0xd0;0x73;0xc7];;

let HT_BIN_GUARD_EXEC = X86_MK_EXEC_RULE ht_bin_guard_mc;;

let ht_bin_arg = new_definition
 `ht_bin_arg (w:int32) = if bit 31 w then word_and w (word 2147483647) else w`;;

let ht_bin_allowed = new_definition
 `ht_bin_allowed (n:int32) (p:int32) (x:int32) (w:int32) <=>
    if bit 31 w then
      val p < 134217664 /\ 4194304 <= val x /\ val x < val p /\
      4194304 <= val (ht_bin_arg w) /\ val (ht_bin_arg w) < val p
    else
      val n < 4194240 /\ ~(x = word 0) /\ ~(w = word 0) /\
      val x < val (if val x < 4194304 then n else p) /\
      val w < val (if val w < 4194304 then n else p)`;;

let HT_BIN_PACK = prove
 (`(!(n:int32) (p:int32). word_zx (word_join p n:int64):int32 = n) /\
   (!(n:int32) (p:int32). word_ushr (word_join p n:int64) 32 = word_zx p) /\
   (!(x:int32) y b. word_zx (if b then word_zx x:int64 else word_zx y):int32 =
                     if b then x else y)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY COND_CASES_TAC THEN CONV_TAC WORD_BLAST);;

let ht_bin_guard_spec =
 `!pc stack ra nodes nt types (x:int32) (w:int32) (n:int32) (p:int32).
     ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_guard_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;types;word_zx x;word_zx w;word_join p n] s)
     (\s. if ht_bin_allowed n p x w then
            read RIP s = word (pc + 115) /\ read RSP s = stack /\
            read (memory :> bytes64 stack) s = ra /\
            C_ARGUMENTS [nodes;nt;types;word_zx x;word_zx (ht_bin_arg w);
                         word_zx (if bit 31 w then p else n)] s
          else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
               read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RAX;R8;R9;R10] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let HT_BIN_SIGN = prove
 (`!w:int32. ival w < &0 <=> bit 31 w`,
  REWRITE_TAC[GSYM MSB_IVAL;DIMINDEX_32;ARITH]);;

let ht_bin_guard_base =
 [last(CONJUNCTS HT_BIN_ADDR);HT_BIN_PACK;HT_BIN_SIGN;VAL_EQ;
  WORD_AND_REFL;VAL_WORD_SUB_EQ_0];;

let HT_BIN_CMP = prove
 (`!x y:int32. (&(val x) - &(val y):int = &(val(word_sub x y)) <=> ~(val x < val y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_VAL_WORD_SUB_CASES;DIMINDEX_32;GSYM INT_OF_NUM_LT] THEN
  COND_CASES_TAC THEN ASM_INT_ARITH_TAC);;

let ht_bin_guard_simp =
  let cmp i = SPEC (mk_comb(`word:num->int32`,mk_small_numeral i))
                (GEN `y:int32` (SPEC_ALL HT_BIN_CMP))
                |> REWRITE_RULE[VAL_WORD;DIMINDEX_32] |> CONV_RULE NUM_REDUCE_CONV
                |> GEN_ALL in
  [cmp 4194304;cmp 134217664;cmp 4194240;HT_BIN_CMP;COND_SWAP;VAL_EQ_0] @ ht_bin_guard_base;;

let ht_bin_branch tm =
  RULE_ASSUM_TAC (REWRITE_RULE ht_bin_guard_simp) THEN
  ASM_CASES_TAC tm THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th);;

let ht_bin_finish =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC([ht_bin_allowed;ht_bin_arg;GSYM NOT_LT] @ ht_bin_guard_simp);;

let ht_bin_check i j cond =
  X86_STEPS_TAC HT_BIN_GUARD_EXEC (i--j) THEN (let bad = X86_STEPS_TAC HT_BIN_GUARD_EXEC [j+1;j+2] THEN ht_bin_finish in
   if is_neg cond then ht_bin_branch (dest_neg cond) THENL [bad;ALL_TAC]
   else ht_bin_branch cond THENL [ALL_TAC;bad]);;

let ht_bin_pass_p =
  ht_bin_check 5 8 `val(p:int32) < 134217664` THEN
  ht_bin_check 9 10 `~(val(x:int32) < 4194304)` THEN
  ht_bin_check 11 12 `val(x:int32) < val(p:int32)` THEN
  ht_bin_check 13 14 `~(val(word_and (w:int32) (word 2147483647)) < 4194304)` THEN
  ht_bin_check 15 16 `val(word_and (w:int32) (word 2147483647)) < val(p:int32)` THEN
  ht_bin_finish;;

let ht_bin_pass_n =
  ht_bin_check 5 7 `val(n:int32) < 4194240` THEN
  ht_bin_check 8 9 `~((x:int32) = word 0)` THEN
  ht_bin_check 10 11 `~((w:int32) = word 0)` THEN
  ht_bin_check 12 16 `val(x:int32) < val(if val x < 4194304 then n:int32 else p)` THEN
  ht_bin_check 17 20 `val(w:int32) < val(if val w < 4194304 then n:int32 else p)` THEN
  ht_bin_finish;;

let HT_BIN_GUARD_RAW = prove
 (ht_bin_guard_spec,
  REWRITE_TAC[fst HT_BIN_GUARD_EXEC;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_BIN_GUARD_EXEC (1--4) THEN ht_bin_branch `bit 31 (w:int32)` THENL
   [ht_bin_pass_p;ht_bin_pass_n]);;

let ht_bin_dest = new_definition
 `ht_bin_dest (n:int32) (p:int32) (w:int32) = if bit 31 w then p else n`;;

let ht_bin_next_n = new_definition
 `ht_bin_next_n (n:int32) (w:int32) = if bit 31 w then val n else val n + 1`;;

let ht_bin_next_p = new_definition
 `ht_bin_next_p (p:int32) (w:int32) = if bit 31 w then val p + 1 else val p`;;

let HT_BIN_ALLOWED = prove
 (`!n p x w g.
     ht_bin_bounds 1 (val n) (val p) /\ ht_bin_allowed n p x w ==>
     ht_bin_fresh 1 (val n) (val p) (ht_bin_dest n p w) (ht_bin_next_n n w) (ht_bin_next_p p w) /\
     ht_bin_child (val n) (val p) g (ht_bin_dest n p w) x (g x) /\
     ht_bin_child (val n) (val p) g (ht_bin_dest n p w) (ht_bin_arg w) (g (ht_bin_arg w))`,
  REWRITE_TAC[ht_bin_fresh;ht_bin_bounds;ht_bin_child;ht_bin_live;ht_bin_pers;
              ht_bin_dest;ht_bin_next_n;ht_bin_next_p;ht_bin_allowed;ht_bin_arg] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let HT_BIN_GUARD_READ = prove
 (`!s t. (MAYCHANGE [RIP;RSP;RAX;R8;R9;R10] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t ==> read memory t = read memory s`,
  REWRITE_TAC[SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC (LAND_CONV (DEPTH_CONV COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV)) THEN REFL_TAC);;
