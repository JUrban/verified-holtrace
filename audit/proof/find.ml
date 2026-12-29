(* Collision chains. Logical slot numbers start at zero. Physical links
   are one-based, with zero denoting the end of the chain. *)
needs "x86/proofs/base.ml";;

let ht_find_mc = define_assert_from_elf "ht_find_mc" "../find.o"
 [0x48;0x89;0xf0;0x48;0x85;0xf6;0x74;0x12;0x48;0x8d;0x4c;
  0x36;0xfe;0x48;0x3b;0x14;0xcf;0x74;0x07;0x48;0x8b;0x74;
  0xcf;0x08;0xeb;0xe6;0xc3];;

let HT_FIND_EXEC = X86_MK_EXEC_RULE ht_find_mc;;

let ht_head = new_recursive_definition list_RECURSION
 `(ht_head [] = 0) /\
  (ht_head (CONS (p:num#int64) xs) = SUC(FST p))`;;

let ht_find = new_recursive_definition list_RECURSION
 `(ht_find [] (k:int64) = 0) /\
  (ht_find (CONS p xs) k = if SND p = k then SUC(FST p) else ht_find xs k)`;;

let ht_links = new_recursive_definition list_RECURSION
 `(ht_links [] = []) /\
  (ht_links (CONS p xs) = CONS (p,2 * ht_head xs) (ht_links xs))`;;

let ht_chain = new_definition
 `ht_chain base xs s <=>
    (!i k j. MEM ((i,k),j) (ht_links xs) ==>
       read (memory :> bytes64 (word_add base (word(16*i)))) s = k) /\
    (!i k j. MEM ((i,k),j) (ht_links xs) ==>
       read (memory :> bytes64 (word_add base (word(16*i+8)))) s = word j)`;;

let HT_CHAIN_CONS = prove
 (`!base i k xs s. ht_chain base (CONS (i,k) xs) s <=>
     read (memory :> bytes64 (word_add base (word(16*i)))) s = k /\
     read (memory :> bytes64 (word_add base (word(16*i+8)))) s = word(2 * ht_head xs) /\
     ht_chain base xs s`,
  REWRITE_TAC[ht_chain;ht_links;MEM;PAIR_EQ] THEN MESON_TAC[]);;

let HT_FIND_ZERO = prove
 (`!xs k. ht_find xs k = 0 <=> ~(?i. MEM (i,k) xs)`,
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_find;MEM;PAIR_EQ;NOT_SUC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_SUC] THEN ASM_MESON_TAC[]);;

let HT_FIND_HIT = prove
 (`!xs k i. ht_find xs k = SUC i ==> MEM (i,k) xs`,
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_find;MEM;PAIR_EQ;NOT_SUC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SUC_INJ] THEN ASM_MESON_TAC[]);;


let HT_PAIR_OFFSET = prove
 (`!i. i < 2 EXP 60 ==>
    word_add (word(SUC i)) (word (1 * val (word(SUC i):int64) +
             18446744073709551614)):int64 = word(2*i) /\
    8 * val(word(2*i):int64) = 16*i`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `SUC i < 2 EXP 64 /\ 2*i < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD;MOD_LT;DIMINDEX_64;GSYM WORD_ADD;
    ARITH_RULE `8*(2*i) = 16*i`;
    ARITH_RULE `SUC i + 1*SUC i + 18446744073709551614 = 2*i + 18446744073709551616`;
    prove (`word(x + 18446744073709551616):int64 = word x`,
      REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0])]);;
