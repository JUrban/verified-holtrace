(* Insert or reuse a key, and append the returned ID to the wire slots. *)
needs "../../proof/name_loop.ml";;
needs "../../proof/pair.ml";;
needs "../../proof/emit.ml";;
needs "../../proof/declaration.ml";;

let ht_publish_mc = define_assert_from_elf "ht_publish_mc" "../publish.o"
 ([0x48;0x8b;0x44;0x24;0x08;0x48;0x3b;0x44;0x24;0x10;0x73;0x22;
   0x41;0x51;0xe8;0x1e;0x00;0x00;0x00;0x41;0x59;0x48;0x89;0xf2;
   0x48;0x85;0xc0;0x74;0x10;0x4c;0x8b;0x54;0x24;0x08;0x4b;0x89;
   0x04;0xd1;0x48;0x39;0xc2;0x48;0x0f;0x42;0xd0;0xc3;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bind_mc))));;

let HT_PUBLISH_EXEC = X86_MK_EXEC_RULE ht_publish_mc;;

let ht_published = new_recursive_definition option_RECURSION
 `(ht_published cap ks base tbl ws slots NONE s <=>
     read RAX s = word 0 /\ ht_storage (ht_hash cap) ks base s /\
     ht_heads (ht_hash cap) ks tbl (2 EXP 28) s /\ ht_arena slots ws s) /\
  (ht_published cap ks base tbl ws slots (SOME p) s <=>
     read RAX s = word(SND p) /\ read RDX s = word(LENGTH(FST p)) /\
     ht_storage (ht_hash cap) (FST p) base s /\ ht_heads (ht_hash cap) (FST p) tbl (2 EXP 28) s /\
     ht_arena slots (CONS (word(SND p)) ws) s)`;;

let ht_publish_spec =
 `!ks k base cap tbl slots ws limit pc stack ra.
    LENGTH ks <= cap /\ cap < 2 EXP 31 /\ LENGTH ws <= limit /\ limit <= 2 EXP 61 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    nonoverlapping (slots,8*limit) (base,16*cap) /\
    nonoverlapping (slots,8*limit) (tbl,8*(2 EXP 28)) /\
    nonoverlapping (word pc,LENGTH ht_publish_mc) (word_sub stack (word 16),16) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_publish_mc);(word_sub stack (word 16),40)]
                      [(base,16*cap);(tbl,8*(2 EXP 28));(slots,8*limit)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_publish_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = word(LENGTH ws) /\
           read (memory :> bytes64 (word_add stack (word 16))) s = word limit /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;tbl;slots] s /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 28) s /\
           ht_arena slots ws s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_published cap ks base tbl ws slots
             (if LENGTH ws < limit then ht_intern (ht_hash cap) cap ks k else NONE) s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_add tbl (word(8*ht_hash cap k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap);memory :> bytes(slots,8*limit)])`;;

let HT_PUBLISH_SUBROUTINE = prove
 (ht_publish_spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_PUBLISH_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_arena;HT_STORAGE;ht_heads] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(ws:int64 list)):int64) = LENGTH ws /\
                val(word limit:int64) = limit /\ cap <= 2 EXP 60` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN ASM_CASES_TAC `LENGTH(ws:int64 list) < limit` THENL
   [ALL_TAC; X86_STEPS_TAC HT_PUBLISH_EXEC (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_published;HT_STORAGE;ht_heads;ht_arena]] THEN
  ASSUME_TAC(SPECL [`cap:num`;`k:int64`] HT_HASH_BOUND) THEN
  X86_STEPS_TAC HT_PUBLISH_EXEC (1--5) THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_publish_mc,HT_PUBLISH_EXEC,49,ht_bind_mc,REWRITE_RULE[HT_STORAGE;ht_heads] HT_BIND_SUBROUTINE)
   [`ks:int64 list`;`k:int64`;`base:int64`;`cap:num`;`tbl:int64`;`pc + 49`;
    `word_sub stack (word 16):int64`;`word(pc+19):int64`] 6 THEN
  HT_PAIR_STACK_TAC THEN
  ASM_CASES_TAC `ht_intern (ht_hash cap) cap ks k = NONE` THENL
   [RULE_ASSUM_TAC (REWRITE_RULE [ASSUME `ht_intern (ht_hash cap) cap ks k = NONE`;
       ht_intern_result;HT_STORAGE;ht_heads]) THEN
    REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
    X86_STEPS_TAC HT_PUBLISH_EXEC [7] THEN HT_PAIR_STACK_TAC THEN
    X86_STEPS_TAC HT_PUBLISH_EXEC (8--11) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ASSUME `ht_intern (ht_hash cap) cap ks k = NONE`;ht_published;HT_STORAGE;
                    ht_heads;ht_arena];ALL_TAC] THEN
  SUBGOAL_THEN `?ks' j. ht_intern (ht_hash cap) cap ks k = SOME(ks',j)`
      (X_CHOOSE_THEN `ks':int64 list` (X_CHOOSE_THEN `j:num` ASSUME_TAC)) THENL
   [UNDISCH_TAC `~(ht_intern (ht_hash cap) cap ks k = NONE)` THEN
    SPEC_TAC (`ht_intern (ht_hash cap) cap ks k`,`p:(int64 list#num)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ks:int64 list`;`cap:num`;`k:int64`;`ks':int64 list`;`j:num`]
               HT_NAME_BOUNDS) THEN
  ASM_REWRITE_TAC[ht_published;HT_ARENA_CONS;ht_arena;HT_STORAGE;ht_heads] THEN STRIP_TAC THEN
  UNDISCH_TAC `ht_intern_result (ht_hash cap) ks base tbl (2 EXP 28)
                (ht_intern (ht_hash cap) cap ks k) s6` THEN
  ASM_REWRITE_TAC[ht_intern_result;HT_STORAGE;ht_heads] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(ks:int64 list)):int64) = LENGTH ks /\
                val(word j:int64) = j /\ ~(j=0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_PUBLISH_EXEC [7] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_PUBLISH_EXEC (8--15) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let HT_TY_ENTRIES_EXTEND = prove
 (`!types types' us ws.
    ht_entries (ht_type_slot types) us ws /\ (!i x. types i x ==> types' i x) ==>
    ht_entries (ht_type_slot types') us ws`,
  REWRITE_TAC[ht_type_slot;ht_entries] THEN MESON_TAC[]);;

let HT_TYPES_EXTEND = prove
 (`!names types ks names'.
    ht_graph (ht_tykey names) types ks /\ (!i x. names i x ==> names' i x)
    ==> ht_graph (ht_tykey names') types ks`,
  REWRITE_TAC[ht_graph] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`i:num`;`k:int64`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `t:type` THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`id:num`;`t:type`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`i:num`;`k:int64`] THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_TYKEY_EXTEND THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`] THEN
  ASM_REWRITE_TAC[]);;

let ht_type_post = new_definition
 `ht_type_post names types us ks ty base cap tbl slots limit s <=>
   (if val(read RAX s) = 0 then LENGTH ks = cap \/ LENGTH us = limit
    else
     LENGTH us < limit /\
     ?types' ks' ws'.
       ht_dictionary (ht_hash cap) cap base tbl (2 EXP 28) ks' s /\
       ht_graph (ht_tykey names) types' ks' /\ types' (val(read RAX s)) ty /\
       LENGTH ks' = val(read RDX s) /\ (!i x. types i x ==> types' i x) /\
       ht_arena slots ws' s /\ ht_entries (ht_type_slot types') (CONS ty us) ws')`;;

let HT_PUBLISH_OUTPUT = prove
 (`!names types us ks k ty base cap tbl slots ws limit s.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ ht_tykey names types k ty /\
    ht_entries (ht_type_slot types) us ws /\
    LENGTH ks <= cap /\ cap < 2 EXP 31 /\ LENGTH ws <= limit /\
    ht_published cap ks base tbl ws slots
        (if LENGTH ws < limit then ht_intern (ht_hash cap) cap ks k else NONE) s
    ==> ht_type_post names types us ks ty base cap tbl slots limit s`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `LENGTH(ws:int64 list) < limit` THENL
   [ALL_TAC;ASM_REWRITE_TAC[ht_published;ht_type_post] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ASM_MESON_TAC[ht_entries;LE_ANTISYM;NOT_LT]] THEN
  ASM_CASES_TAC `ht_intern (ht_hash cap) cap ks k = NONE` THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HT_INTERN_FULL]) THEN
    ASM_REWRITE_TAC[ht_published;ht_type_post] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `?ks' j. ht_intern (ht_hash cap) cap ks k = SOME(ks',j)`
      (X_CHOOSE_THEN `ks':int64 list` (X_CHOOSE_THEN `j:num` ASSUME_TAC)) THENL
   [UNDISCH_TAC `~(ht_intern (ht_hash cap) cap ks k = NONE)` THEN
    SPEC_TAC (`ht_intern (ht_hash cap) cap ks k`,`p:(int64 list#num)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_published;ht_type_post] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ht_tykey names`;`types:num->type->bool`;`ks:int64 list`;`ht_hash cap:int64->num`;
    `cap:num`;`k:int64`;`ty:type`;`ks':int64 list`;`j:num`] HT_GRAPH_INTERN) THEN
  ASM_SIMP_TAC[HT_TY_CODEC] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ks:int64 list`;`cap:num`;`k:int64`;`ks':int64 list`;`j:num`]
               HT_NAME_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word j:int64) = j /\ ~(j=0) /\
                val(word(LENGTH(ks':int64 list)):int64) = LENGTH ks'` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (us:type list) < limit` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_entries];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC
    [`nodes':num->type->bool`;`ks':int64 list`;`CONS (word j:int64) ws`] THEN
  ASM_REWRITE_TAC[ht_dictionary;HT_ENTRIES_CONS] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ht_graph];REWRITE_TAC[ht_type_slot] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC HT_TY_ENTRIES_EXTEND THEN EXISTS_TAC `types:num->type->bool` THEN
    ASM_REWRITE_TAC[]]);;

let HT_PUBLISH_TYPE = prove
 (`!names types us ty ks k base cap tbl slots ws limit pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ ht_tykey names types k ty /\
    ht_entries (ht_type_slot types) us ws /\
    LENGTH ks <= cap /\ cap < 2 EXP 31 /\ LENGTH ws <= limit /\ limit <= 2 EXP 61 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    nonoverlapping (slots,8*limit) (base,16*cap) /\
    nonoverlapping (slots,8*limit) (tbl,8*(2 EXP 28)) /\
    nonoverlapping (word pc,LENGTH ht_publish_mc) (word_sub stack (word 16),16) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_publish_mc);(word_sub stack (word 16),40)]
                      [(base,16*cap);(tbl,8*(2 EXP 28));(slots,8*limit)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_publish_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = word(LENGTH ws) /\
           read (memory :> bytes64 (word_add stack (word 16))) s = word limit /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;tbl;slots] s /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 28) s /\
           ht_arena slots ws s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_type_post names types us ks ty base cap tbl slots limit s)
      (MAYCHANGE [RIP;RSP;RAX;RDX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_add tbl (word(8*ht_hash cap k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap);memory :> bytes(slots,8*limit)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_published cap ks base tbl ws slots
           (if LENGTH ws < limit then ht_intern (ht_hash cap) cap ks k else NONE) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_PUBLISH_OUTPUT THEN
    MAP_EVERY EXISTS_TAC [`k:int64`;`ws:int64 list`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_PUBLISH_SUBROUTINE THEN ASM_REWRITE_TAC[]]);;
