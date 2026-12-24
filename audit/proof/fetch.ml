(* Dispatch through the verified reference decoder and read the concrete
   arena. Scratch space is confined to the two words below the return PC. *)
needs "../../proof/index_contract.ml";;
needs "../../proof/arena.ml";;

let ht_fetch_mc = define_assert_from_elf "ht_fetch_mc" "../fetch.o"
 ([0x4d;0x8d;0x04;0xc8;0x41;0x50;0xe8;0x10;0;0;0;0x41;0x58;
   0x48;0x83;0xfa;0xff;0x74;0x07;0x48;0xf7;0xd0;0x49;0x8b;0x04;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_index_mc))));;

let HT_FETCH_EXEC = X86_MK_EXEC_RULE ht_fetch_mc;;

let ht_fetch_result = new_recursive_definition option_RECURSION
 `(ht_fetch_result xs NONE s <=> read RDX s = word 18446744073709551615) /\
  (ht_fetch_result xs (SOME (p:num#num list)) s <=>
     read RAX s = EL (FST p) xs /\ read RDX s = word(LENGTH(SND p)))`;;


let HT_BYTE_BOUND = prove
 (`!P. (!c:byte. P (val c)) <=> (!n. n < 256 ==> P n)`,
  GEN_TAC THEN EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM (MP_TAC o SPEC `word n:byte`) THEN
    ASM_SIMP_TAC[VAL_WORD;DIMINDEX_8;ARITH;MOD_LT];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC (SPEC `c:byte` (INST_TYPE [`:8`,`:N`] VAL_BOUND)) THEN
    REWRITE_TAC[DIMINDEX_8;ARITH]]);;

let HT_DIGITS_BOUND = prove
 (`!tbl s. ht_digits tbl s <=>
     !i. i < 256 ==> read (memory :> bytes8 (word_add tbl (word i))) s =
               word (ht_class i)`,
  REWRITE_TAC[ht_digits;word_zx;GSYM HT_BYTE_BOUND]);;

let HT_SHORTS_BOUND = prove
 (`!tbl s. ht_shorts tbl s <=>
     !i. i < 256 ==> read (memory :> bytes8 (word_add tbl (word(i+256)))) s =
               word (ht_short i)`,
  REWRITE_TAC[ht_shorts;word_zx;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM HT_BYTE_BOUND]);;

let HT_FETCH_SUBROUTINE = prove
 (`!bs a tbl xs base pc stack ra.
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH xs <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 16),16))
      [(word pc,LENGTH ht_fetch_mc); (a,LENGTH bs); (tbl,512); (base,8 * LENGTH xs)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_fetch_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH xs);base] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena base xs s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_fetch_result xs (ht_read_index (LENGTH xs) (MAP val bs)) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16))])`,
  REWRITE_TAC[ALL;fst HT_FETCH_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(xs:int64 list) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_FETCH_EXEC [1;2;3] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE `word_sub (word_sub s (word 8)) (word 8):int64 = word_sub s (word 16)`]) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_fetch_mc,HT_FETCH_EXEC,27,ht_index_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_INDEX_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`LENGTH(xs:int64 list)`;
    `pc + 27`;`word_sub stack (word 16):int64`;`word(pc+11):int64`] 4 THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`]) THEN
  ASM_CASES_TAC `ht_read_index (LENGTH(xs:int64 list)) (MAP val (bs:byte list)) = NONE` THENL
   [FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th;ht_id_result]) THEN
                            ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_FETCH_EXEC [5] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
      `word_add (word_sub s (word 8)) (word 8):int64 = s`]) THEN
    X86_STEPS_TAC HT_FETCH_EXEC [6;7;8] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_fetch_result;WORD_RULE
       `word_add (word_sub s (word 8)) (word 8):int64 = s`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i ys. ht_read_index (LENGTH(xs:int64 list)) (MAP val (bs:byte list)) = SOME(i,ys)`
   (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `ys:num list` ASSUME_TAC)) THENL
   [UNDISCH_TAC `~(ht_read_index (LENGTH(xs:int64 list)) (MAP val (bs:byte list)) = NONE)` THEN
    SPEC_TAC (`ht_read_index (LENGTH(xs:int64 list)) (MAP val (bs:byte list))`,
              `p:(num#num list)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LENGTH_MAP] o
               MATCH_MP HT_INDEX o REWRITE_RULE[HT_READ_INDEX]) THEN
  UNDISCH_TAC `ht_id_result (ht_read_index (LENGTH(xs:int64 list))
                                             (MAP val (bs:byte list))) s4` THEN
  ASM_REWRITE_TAC[ht_id_result;ht_fetch_result] THEN STRIP_TAC THEN
  X86_STEPS_TAC HT_FETCH_EXEC [5] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word_sub s (word 8)) (word 8):int64 = s`]) THEN
  X86_STEPS_TAC HT_FETCH_EXEC [6;7] THEN
  SUBGOAL_THEN
   `~(val(word_sub (word(LENGTH(ys:num list))) (word 18446744073709551615):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `LENGTH(ys:num list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_FETCH_EXEC [8] THEN
  X86_VSTEPS_TAC HT_FETCH_EXEC [9] THEN
  SUBGOAL_THEN `read RAX s9 = EL i (xs:int64 list)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `word (8 * val(word(LENGTH(xs:int64 list)):int64) +
            8 * val(word_not (word i):int64)):int64 = word (8 * (LENGTH xs - 1 - i))`
      ASSUME_TAC THENL
     [SUBGOAL_THEN `i < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      ASM_SIMP_TAC[VAL_WORD_NOT;VAL_WORD;MOD_LT;DIMINDEX_64;
        ARITH_RULE `i < n ==> i < 2 EXP 64 ==>
         8 * n + 8 * (2 EXP 64 - 1 - i) = 8 * (n - 1 - i) + 8 * 2 EXP 64`;
        prove (`word(x + 8 * 2 EXP 64):int64 = word x`,
          REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0])];
      ASM_SIMP_TAC[]]; ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s9" THEN X86_STEPS_TAC HT_FETCH_EXEC [10] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* R permits multiple IDs for equal objects. Nothing here assumes the
   converse or infers mathematical equality from a hash. *)
let ht_entries = new_definition
 `ht_entries (R:A->int64->bool) xs ws <=>
    LENGTH ws = LENGTH xs /\
    (!i. i < LENGTH xs ==> R (EL i xs) (EL i ws))`;;

let ht_fetch_contract = new_definition
 `ht_fetch_contract (R:A->int64->bool) xs bs s <=>
   (read RDX s = word 18446744073709551615 <=>
         ~(?i ys. ht_index (LENGTH xs) bs i ys)) /\
   (!i ys. ht_index (LENGTH xs) bs i ys ==>
       R (EL i xs) (read RAX s) /\ i < LENGTH xs /\
       val(read RDX s) = LENGTH ys /\ LENGTH ys < LENGTH bs)`;;

let HT_FETCH_RESULT = prove
 (`!R (xs:A list) ws bs s.
    ht_entries R xs ws /\ LENGTH bs < 2 EXP 64 - 1 /\
    ht_fetch_result ws (ht_read_index (LENGTH xs) bs) s
    ==> ht_fetch_contract R xs bs s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_entries;ht_fetch_contract] THEN
  ASM_CASES_TAC `?i ys. ht_index (LENGTH(xs:A list)) bs i ys` THENL
   [FIRST_ASSUM (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `ys:num list` ASSUME_TAC)) THEN
    SUBGOAL_THEN `ht_read_index (LENGTH(xs:A list)) bs = SOME(i,ys)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[HT_READ_INDEX];ALL_TAC] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_INDEX) THEN
    ASM_REWRITE_TAC[ht_fetch_result] THEN STRIP_TAC THEN
    SUBGOAL_THEN `LENGTH(ys:num list) < 2 EXP 64`
      ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM VAL_EQ] THEN
      ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`j:num`;`zs:num list`] THEN DISCH_TAC THEN
      SUBGOAL_THEN `j:num = i /\ zs:num list = ys` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[HT_INDEX_UNIQUE]; ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]]];
    SUBGOAL_THEN `ht_read_index (LENGTH(xs:A list)) bs = NONE` ASSUME_TAC THENL
     [UNDISCH_TAC `~(?i ys. ht_index (LENGTH(xs:A list)) bs i ys)` THEN
      REWRITE_TAC[GSYM HT_READ_INDEX] THEN
      SPEC_TAC(`ht_read_index (LENGTH(xs:A list)) bs`,`p:(num#num list)option`) THEN
      MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
      ASM_REWRITE_TAC[ht_fetch_result] THEN ASM_MESON_TAC[]]]);;


let HT_FETCH_CONTRACT = prove
 (`!R (xs:A list) ws bs a tbl base pc stack ra.
    ht_entries R xs ws /\
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH xs <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 16),16))
      [(word pc,LENGTH ht_fetch_mc); (a,LENGTH bs); (tbl,512); (base,8 * LENGTH xs)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_fetch_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH xs);base] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena base ws s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_fetch_contract R xs (MAP val bs) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16))])`,
  REPEAT STRIP_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_fetch_result ws (ht_read_index (LENGTH(xs:A list)) (MAP val (bs:byte list))) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_FETCH_RESULT THEN EXISTS_TAC `ws:int64 list` THEN
    ASM_REWRITE_TAC[LENGTH_MAP];
    SUBGOAL_THEN `LENGTH (ws:int64 list) = LENGTH (xs:A list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ht_entries];ALL_TAC] THEN
    MP_TAC(SPECL [`bs:byte list`;`a:int64`;`tbl:int64`;`ws:int64 list`;`base:int64`;
                  `pc:num`;`stack:int64`;`ra:int64`] HT_FETCH_SUBROUTINE) THEN
    ASM_REWRITE_TAC[]]);;

