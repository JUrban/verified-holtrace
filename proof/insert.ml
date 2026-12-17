(* Insert into an initialized bucket table. The key must be fresh. *)
needs "../../proof/pool.ml";;

let ht_insert_mc = define_assert_from_elf "ht_insert_mc" "../insert.o"
 [0x31;0xc0;0x48;0x39;0xd6;0x73;0x17;0x4d;0x8b;0x08;0x48;0x8d;0x14;
  0x36;0x48;0x89;0x0c;0xd7;0x4c;0x89;0x4c;0xd7;0x08;0x48;0x8d;0x46;
  0x01;0x49;0x89;0x00;0xc3];;

let HT_INSERT_EXEC = X86_MK_EXEC_RULE ht_insert_mc;;

let ht_storage = new_definition
 `ht_storage hash ks base s <=>
    !d. ht_chain base (ht_bucket hash ks d) s`;;

let ht_heads = new_definition
 `ht_heads hash ks tbl bins s <=>
    !d. d < bins ==>
       read (memory :> bytes64 (word_add tbl (word(8*d)))) s =
       word(ht_head (ht_bucket hash ks d))`;;

let HT_LINK_BOUND = prove
 (`!xs i k j. MEM ((i,k),j) (ht_links xs) ==> MEM (i,k) xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_links;MEM;PAIR_EQ] THEN ASM_MESON_TAC[]);;

let HT_STORAGE = prove
 (`!hash ks base s. ht_storage hash ks base s <=>
     (!d i k j. i < LENGTH ks /\ MEM ((i,k),j) (ht_links (ht_bucket hash ks d)) ==>
       read (memory :> bytes64 (word_add base (word(16*i)))) s = k) /\
     (!d i k j. i < LENGTH ks /\ MEM ((i,k),j) (ht_links (ht_bucket hash ks d)) ==>
       read (memory :> bytes64 (word_add base (word(16*i+8)))) s = word j)`,
  REWRITE_TAC[ht_storage;ht_chain] THEN
  MESON_TAC[HT_LINK_BOUND;HT_BUCKET;HT_RECORD_BOUND]);;

let HT_STORAGE_CONS = prove
 (`!hash ks k base s.
   ht_storage hash (CONS k ks) base s <=>
   read (memory :> bytes64 (word_add base (word (16 * LENGTH ks)))) s = k /\
   read (memory :> bytes64 (word_add base (word (16 * LENGTH ks + 8)))) s =
     word(ht_head (ht_bucket hash ks (hash k))) /\
   ht_storage hash ks base s`,
  REWRITE_TAC[ht_storage;HT_BUCKET_CONS] THEN REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN FIRST_ASSUM (MP_TAC o SPEC `(hash:int64->num) k`) THEN
    REWRITE_TAC[HT_CHAIN_CONS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `d:num`) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[HT_CHAIN_CONS] THEN MESON_TAC[];
    STRIP_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[HT_CHAIN_CONS] THEN ASM_MESON_TAC[]]);;

let HT_HEADS_SPLIT = prove
 (`!hash ks tbl bins n s. n < bins ==>
    (ht_heads hash ks tbl bins s <=>
     read (memory :> bytes64 (word_add tbl (word(8*n)))) s =
       word(ht_head (ht_bucket hash ks n)) /\
     (!d. d < n ==>
       read (memory :> bytes64 (word_add tbl (word(8*d)))) s =
       word(ht_head (ht_bucket hash ks d))) /\
     (!d. n < d /\ d < bins ==>
       read (memory :> bytes64 (word_add tbl (word(8*d)))) s =
       word(ht_head (ht_bucket hash ks d))))`,
  REWRITE_TAC[ht_heads] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[LT_TRANS];
    STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`d:num`;`n:num`] LT_CASES) THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;


let HT_INSERT_SUCCESS = prove
 (`!hash ks k base cap tbl bins pc stack ra.
    LENGTH ks < cap /\ cap <= 2 EXP 60 /\ hash k < bins /\ bins <= 2 EXP 61 /\
    nonoverlapping (base,16*cap) (tbl,8*bins) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_insert_mc);(stack,8)]
                              [(base,16*cap);(tbl,8*bins)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_insert_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;word_add tbl (word(8*hash k))] s /\
           ht_storage hash ks base s /\ ht_heads hash ks tbl bins s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = word(SUC(LENGTH ks)) /\
           ht_storage hash (CONS k ks) base s /\ ht_heads hash (CONS k ks) tbl bins s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add base (word(16*LENGTH ks)));
                  memory :> bytes64 (word_add base (word(16*LENGTH ks+8)));
                  memory :> bytes64 (word_add tbl (word(8*hash k)))])`,
  REWRITE_TAC[ALLPAIRS;ALL;fst HT_INSERT_EXEC;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(ks:int64 list)):int64) = LENGTH ks /\
                val(word cap:int64) = cap /\ val(word(2*LENGTH ks):int64) = 2*LENGTH ks`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[HT_STORAGE_CONS;HT_STORAGE] THEN
  FIRST_ASSUM (fun th -> REWRITE_TAC[MATCH_MP
   (REWRITE_RULE[RIGHT_IMP_FORALL_THM] (SPECL
    [`hash:int64->num`;`ks:int64 list`;`tbl:int64`;`bins:num`;`(hash:int64->num) k`]
    HT_HEADS_SPLIT)) th]) THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_INSERT_EXEC [1;2;3] THEN
  SUBGOAL_THEN `val(word(LENGTH(ks:int64 list)):int64) < val(word cap:int64)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_INSERT_EXEC [4;5] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word n) (word(1*n)):int64 = word(2*n)`]) THEN
  X86_STEPS_TAC HT_INSERT_EXEC [6;7;8;9;10] THEN ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `8*(2*n) = 16*n`]) THEN
  ASM_REWRITE_TAC[ADD1;GSYM WORD_ADD;HT_BUCKET_CONS;ht_head] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC);;


let HT_INSERT_FULL = prove
 (`!base used cap x slot pc stack ra.
     cap <= used /\ used < 2 EXP 64
     ==> ensures x86
       (\s. bytes_loaded s (word pc) ht_insert_mc /\
            read RIP s = word pc /\ read RSP s = stack /\
            read (memory :> bytes64 stack) s = ra /\
            C_ARGUMENTS [base;word used;word cap;x;slot] s)
       (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
            read RAX s = word 0)
       (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[fst HT_INSERT_EXEC;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_INSERT_EXEC [1;2;3] THEN
  SUBGOAL_THEN `val(word cap:int64) <= val(word used:int64)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[VAL_WORD;MOD_LT;DIMINDEX_64;NOT_LT;
      ARITH_RULE `cap <= used ==> used < 2 EXP 64 ==> cap < 2 EXP 64`];
    ALL_TAC] THEN
  X86_STEPS_TAC HT_INSERT_EXEC [4] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[]);;
