needs "x86/proofs/base.ml";;

let ht_walk_mc = define_assert_from_elf "ht_walk_mc" "../walk.o"
 [0x48;0x89;0xc8;0x48;0x85;0xf6;0x74;0x18;0x48;0x0f;0xb6;0x0f;0x48;0xc1;0xe0;0x08;0x48;0x01;0xc8;0x48;0x0f;0xb6;0x04;0x02;0x48;0xff;0xc7;0x48;0xff;0xce;0xeb;0xe3;0xc3];;
let HT_WALK_EXEC = X86_MK_CORE_EXEC_RULE ht_walk_mc;;

let ht_walk = new_recursive_definition list_RECURSION
 `(ht_walk (d:byte->byte->byte) q [] = q) /\
  (ht_walk d q (CONS b bs) = ht_walk d (d q b) bs)`;;

let ht_table = new_definition
 `ht_table a (d:byte->byte->byte) s <=>
   !q b. read (memory :> bytes8
      (word_add a (word_add (word_shl (word_zx q) 8) (word_zx b)))) s = d q b`;;

let HT_BYTES_CONS = prove
 (`!s a b bs. bytes_loaded s a (CONS b bs) <=>
    read (memory :> bytes8 a) s = b /\
    bytes_loaded s (word_add a (word 1)) bs`,
  REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE; LENGTH; bytelist_clauses;
              BYTES8_ELEMENT; READ_ELEMENT; CONS_11]);;

let ht_input = new_definition
 `ht_input s a bs <=> read (memory :> bytelist(a,LENGTH bs)) s = bs`;;

let HT_INPUT_CONS = REWRITE_RULE[bytes_loaded; GSYM ht_input] HT_BYTES_CONS;;

let HT_LOOP = prove
 (`!bs a tbl d q pc. LENGTH bs < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) (BUTLAST ht_walk_mc) /\
           read RIP s = word(pc + 3) /\
           read RDI s = a /\ read RSI s = word(LENGTH bs) /\
           read RDX s = tbl /\ read RAX s = word_zx (q:byte) /\
           ht_input s a bs /\ ht_table tbl d s)
      (\s. read RIP s = word(pc + 32) /\ read RAX s = word_zx (ht_walk d q bs))
      (MAYCHANGE [RIP;RAX;RCX;RDI;RSI] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS; fst HT_WALK_EXEC] THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[ht_walk; LENGTH] THEN DISCH_TAC THEN
    X86_SIM_TAC HT_WALK_EXEC (1--2);
    REWRITE_TAC[ht_walk; LENGTH] THEN DISCH_TAC THEN
    ENSURES_SEQUENCE_TAC `pc + 3`
     `\s. read RDI s = word_add a (word 1) /\ read RSI s = word(LENGTH t) /\
          read RDX s = tbl /\ read RAX s = word_zx (d q h) /\
          ht_input s (word_add a (word 1)) t /\ ht_table tbl d s` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[HT_INPUT_CONS; ht_input; ht_table] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o SPECL [`q:byte`;`h:byte`]) THEN
      X86_STEPS_TAC HT_WALK_EXEC (1--2) THEN
      SUBGOAL_THEN `~(val(word (SUC (LENGTH(t:byte list))):int64) = 0)`
        (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
       [ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT; NOT_SUC];ALL_TAC] THEN
      X86_STEPS_TAC HT_WALK_EXEC (3--5) THEN
      X86_VSTEPS_TAC HT_WALK_EXEC [6] THEN
      SUBGOAL_THEN `read RAX s6 = word_zx (d (q:byte) (h:byte):byte)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[MULT_CLAUSES; WORD_VAL]; ALL_TAC] THEN
      DISCARD_OLDSTATE_TAC "s6" THEN X86_STEPS_TAC HT_WALK_EXEC (7--9) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let HT_WALK_CORE = prove
 (`!bs a tbl d q pc. LENGTH bs < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) (BUTLAST ht_walk_mc) /\
           read RIP s = word pc /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word_zx q] s /\
           ht_input s a bs /\ ht_table tbl d s)
      (\s. read RIP s = word(pc + 32) /\ C_RETURN s = word_zx (ht_walk d q bs))
      (MAYCHANGE [RIP;RAX;RCX;RDI;RSI] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 3`
   `\s. read RDI s = a /\ read RSI s = word(LENGTH bs) /\
        read RDX s = tbl /\ read RAX s = word_zx (q:byte) /\
        ht_input s a bs /\ ht_table tbl d s` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_input; ht_table; SOME_FLAGS; fst HT_WALK_EXEC] THEN
    X86_SIM_TAC HT_WALK_EXEC [1];
    MATCH_MP_TAC (REWRITE_RULE[SOME_FLAGS] HT_LOOP) THEN ASM_REWRITE_TAC[]]);;

let HT_WALK_SUBROUTINE = prove
 (`!bs a tbl d q pc sp ret. LENGTH bs < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_walk_mc /\
           read RIP s = word pc /\
           read RSP s = sp /\ read (memory :> bytes64 sp) s = ret /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word_zx q] s /\
           ht_input s a bs /\ ht_table tbl d s)
      (\s. read RIP s = ret /\ read RSP s = word_add sp (word 8) /\
           C_RETURN s = word_zx (ht_walk d q bs))
      (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`,
  X86_PROMOTE_RETURN_NOSTACK_TAC ht_walk_mc HT_WALK_CORE);;

(* Flatten a two-dimensional byte lookup exactly as the linker data does. *)
let HT_TABLE_OFFSET = prove
 (`!q:byte b:byte.
     val (word_add (word_shl (word_zx q) 8) (word_zx b):int64) =
       256 * val q + val b /\
     256 * val q + val b < 65536`,
  REPEAT GEN_TAC THEN
  MP_TAC (ISPEC `q:byte` VAL_BOUND) THEN MP_TAC (ISPEC `b:byte` VAL_BOUND) THEN
  SIMP_TAC[VAL_WORD_ADD;VAL_WORD_SHL;VAL_WORD_ZX;DIMINDEX_64;DIMINDEX_8;ARITH] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `x < 256 ==> 256*x < 18446744073709551616`;
               ARITH_RULE `x < 256 /\ y < 256 ==> 256*x+y < 18446744073709551616`] THEN
  ASM_ARITH_TAC);;
