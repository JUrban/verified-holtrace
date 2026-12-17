(* The combined routine uses the bucket selected by its caller. The two
   inlined objects are checked byte for byte against their own proofs. *)
needs "../../proof/insert.ml";;

let ht_intern_mc = define_assert_from_elf "ht_intern_mc" "../intern.o"
 ([0x56;0x49;0x89;0xd1;0x48;0x89;0xca;0x49;0x8b;0x30;0xe8;0x2c;
   0x00;0x00;0x00;0x48;0x89;0xd1;0x4c;0x89;0xca;0x5e;0x48;0x85;
   0xc0;0x74;0x01;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_insert_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_find_mc))));;

let HT_INTERN_EXEC = X86_MK_EXEC_RULE ht_intern_mc;;

let HT_FIND_STORED = prove
 (`!hash ks base k pc stack ra.
    LENGTH ks <= 2 EXP 60 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_find_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(ht_head (ht_bucket hash ks (hash k)));k] s /\
           ht_storage hash ks base s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RAX s = word(ht_id hash ks k))
      (MAYCHANGE [RIP;RSP;RAX;RCX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_id] THEN
  ENSURES_PRECONDITION_TAC
    `\s. bytes_loaded s (word pc) ht_find_mc /\
         read RIP s = word pc /\ read RSP s = stack /\
         read (memory :> bytes64 stack) s = ra /\
         C_ARGUMENTS [base;word(ht_head (ht_bucket hash ks (hash k)));k] s /\
         ht_chain base (ht_bucket hash ks (hash k)) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_storage] THEN MESON_TAC[];
    MATCH_MP_TAC HT_FIND_SUBROUTINE THEN ASM_MESON_TAC[HT_BUCKET_BOUNDS]]);;

let ht_intern_result = new_recursive_definition option_RECURSION
 `(ht_intern_result hash ks base tbl bins NONE s <=>
     read RAX s = word 0 /\ ht_storage hash ks base s /\ ht_heads hash ks tbl bins s) /\
  (ht_intern_result hash ks base tbl bins (SOME p) s <=>
     read RAX s = word(SND p) /\ ht_storage hash (FST p) base s /\
     ht_heads hash (FST p) tbl bins s)`;;


let HT_INTERN_SUBROUTINE = prove
 (`!hash ks k base cap tbl bins pc stack ra.
    LENGTH ks <= cap /\ cap <= 2 EXP 60 /\ hash k < bins /\ bins <= 2 EXP 61 /\
    nonoverlapping (base,16*cap) (tbl,8*bins) /\
    nonoverlapping (word pc,LENGTH ht_intern_mc) (word_sub stack (word 16),16) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_intern_mc);(word_sub stack (word 16),24)]
                              [(base,16*cap);(tbl,8*bins)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_intern_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;word_add tbl (word(8*hash k))] s /\
           ht_storage hash ks base s /\ ht_heads hash ks tbl bins s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RSI;R9] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_add tbl (word(8*hash k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ALLPAIRS;ALL;fst HT_INTERN_EXEC;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ks:int64 list) <= 2 EXP 60` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[HT_STORAGE;ht_heads] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM (fun th -> ASSUME_TAC(MATCH_MP (SPEC `(hash:int64->num) k` th)
                                  (ASSUME `(hash:int64->num) k < bins`))) THEN
  X86_STEPS_TAC HT_INTERN_EXEC [1;2;3;4;5] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_sub (word_sub s (word 8)) (word 8):int64 = word_sub s (word 16)`]) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_intern_mc,HT_INTERN_EXEC,59,ht_find_mc,REWRITE_RULE[HT_STORAGE] HT_FIND_STORED)
   [`hash:int64->num`;`ks:int64 list`;`base:int64`;`k:int64`;
    `pc + 59`;`word_sub stack (word 16):int64`;`word(pc+15):int64`] 6 THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word_sub s (word 16)) (word 8):int64 = word_sub s (word 8)`]) THEN
  X86_STEPS_TAC HT_INTERN_EXEC [7;8;9;10;11] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word_sub s (word 8)) (word 8):int64 = s`]) THEN
  SUBGOAL_THEN `val(word(ht_id hash ks k):int64) = ht_id hash ks k`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(SPECL [`hash:int64->num`;`ks:int64 list`;`k:int64`] HT_ID_BOUND) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `ht_id hash ks k = 0` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[ht_intern;LET_DEF;LET_END_DEF;ht_intern_result;HT_STORAGE;ht_heads] THENL
   [ALL_TAC;
    X86_STEPS_TAC HT_INTERN_EXEC [12] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `LENGTH (ks:int64 list) < cap` THEN
  ASM_REWRITE_TAC[ht_intern_result;HT_STORAGE;ht_heads] THENL
   [X86_SUBROUTINE_SIM_TAC
     (ht_intern_mc,HT_INTERN_EXEC,28,ht_insert_mc,
      REWRITE_RULE[HT_STORAGE;ht_heads] HT_INSERT_SUCCESS)
     [`hash:int64->num`;`ks:int64 list`;`k:int64`;`base:int64`;`cap:num`;
      `tbl:int64`;`bins:num`;`pc + 28`;`stack:int64`;`ra:int64`] 12 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `cap <= LENGTH (ks:int64 list) /\ LENGTH ks < 2 EXP 64`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    X86_SUBROUTINE_SIM_TAC
     (ht_intern_mc,HT_INTERN_EXEC,28,ht_insert_mc,HT_INSERT_FULL)
     [`base:int64`;`LENGTH (ks:int64 list)`;`cap:num`;`k:int64`;
      `word_add tbl (word(8*(hash:int64->num) k)):int64`;
      `pc + 28`;`stack:int64`;`ra:int64`] 12 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let ht_dictionary = new_definition
 `ht_dictionary hash cap base tbl bins ks s <=>
    ht_canonical ks /\ LENGTH ks <= cap /\
    ht_storage hash ks base s /\ ht_heads hash ks tbl bins s`;;

let HT_DICTIONARY_EMPTY = prove
 (`!hash cap base tbl bins s.
     ht_dictionary hash cap base tbl bins [] s <=>
     !i. i < bins ==> read (memory :> bytes64 (word_add tbl (word(8*i)))) s = word 0`,
  REWRITE_TAC[ht_dictionary;HT_CANONICAL;LENGTH;LE_0;ht_storage;ht_heads;
              ht_bucket;ht_records;FILTER;ht_head;ht_chain;ht_links;MEM]);;

let ht_intern_contract = new_definition
 `ht_intern_contract hash cap base tbl bins ks k s <=>
     if val(read RAX s) = 0 then
       ~MEM k ks /\ LENGTH ks = cap /\ ht_dictionary hash cap base tbl bins ks s
     else
       ?ks'. ht_dictionary hash cap base tbl bins ks' s /\
             val(read RAX s) = ht_id hash ks' k /\ MEM k ks' /\
             LENGTH ks' = (if MEM k ks then LENGTH ks else SUC(LENGTH ks)) /\
             (!i x. MEM (i,x) (ht_records ks) ==> MEM (i,x) (ht_records ks'))`;;

let HT_INTERN_LENGTH = prove
 (`!hash cap ks k ks' id. ht_intern hash cap ks k = SOME(ks',id) ==>
     LENGTH ks' = (if MEM k ks then LENGTH ks else SUC(LENGTH ks))`,
  REWRITE_TAC[ht_intern;LET_DEF;LET_END_DEF;HT_ID_MISS] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ] THEN ASM_MESON_TAC[LENGTH]);;

let HT_INTERN_POST = prove
 (`!hash cap ks k base tbl bins s.
    ht_canonical ks /\ LENGTH ks <= cap /\ cap <= 2 EXP 60 /\
    ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s ==>
    ht_intern_contract hash cap base tbl bins ks k s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_intern_contract] THEN
  ASM_CASES_TAC `ht_intern hash cap ks k = NONE` THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[HT_INTERN_FULL]) THEN
    ASM_REWRITE_TAC[ht_intern_result] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[VAL_WORD_0;ht_dictionary] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?ks' id. ht_intern hash cap ks k = SOME(ks',id)`
    (X_CHOOSE_THEN `ks':int64 list` (X_CHOOSE_THEN `id:num` ASSUME_TAC)) THENL
   [UNDISCH_TAC `~(ht_intern hash cap ks k = NONE)` THEN
    SPEC_TAC(`ht_intern hash cap ks k`,`p:(int64 list#num)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_intern_result] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`hash:int64->num`;`cap:num`;`ks:int64 list`;`k:int64`;
                `ks':int64 list`;`id:num`] HT_INTERN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `id < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP HT_RECORD_BOUND) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `val(word id:int64) = id` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN EXISTS_TAC `ks':int64 list` THEN
  ASM_REWRITE_TAC[ht_dictionary] THEN
  ASM_MESON_TAC[HT_ID_EXACT;HT_RECORD_KEY;HT_INTERN_LENGTH]);;

let HT_INTERN_CONTRACT = prove
 (`!hash ks k base cap tbl bins pc stack ra.
    cap <= 2 EXP 60 /\ hash k < bins /\ bins <= 2 EXP 61 /\
    nonoverlapping (base,16*cap) (tbl,8*bins) /\
    nonoverlapping (word pc,LENGTH ht_intern_mc) (word_sub stack (word 16),16) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_intern_mc);(word_sub stack (word 16),24)]
                              [(base,16*cap);(tbl,8*bins)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_intern_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;word_add tbl (word(8*hash k))] s /\
           ht_dictionary hash cap base tbl bins ks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_intern_contract hash cap base tbl bins ks k s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RSI;R9] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_add tbl (word(8*hash k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ht_dictionary] THEN REPEAT STRIP_TAC THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_INTERN_POST THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_INTERN_SUBROUTINE THEN ASM_REWRITE_TAC[]]);;
