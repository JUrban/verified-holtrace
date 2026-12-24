(* The two private initial records are Bool followed by raw Ind.
   No type or term slot in the input has been issued. *)
needs "../../proof/type_store.ml";;

let ht_td_seed = new_definition
 `ht_td_seed i ty <=> i = 1 /\ ty = Bool \/ i = 2 /\ ty = Ind`;;

let HT_TD_SEED_CODES = prove
 (`ht_codes ht_td_seed`,
  REWRITE_TAC[ht_codes;ht_td_seed] THEN MESON_TAC[ARITH_RULE `~(1 = 2)`;type_DISTINCT]);;

let HT_TD_SEED_KEYS = prove
 (`!names. ht_tykey names ht_td_seed (word 0) Bool /\
           ht_tykey names ht_td_seed (word 1) Ind`,
  GEN_TAC THEN REWRITE_TAC[ht_tykey;ht_tyshape] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`0`;`0`;`0`];MAP_EVERY EXISTS_TAC [`0`;`0`;`1`]] THEN
  REWRITE_TAC[ht_pack;ARITH]);;

let HT_TD_SEED_GRAPH = prove
 (`!names. ht_graph (ht_tykey names) ht_td_seed [word 1;word 0]`,
  GEN_TAC THEN MP_TAC(SPEC `names:num->string->bool` HT_TD_SEED_KEYS) THEN
  REWRITE_TAC[ht_graph;HT_TD_SEED_CODES;HT_CANONICAL;ht_records;LENGTH;MEM;PAIR_EQ;
     ARITH;EQT_ELIM (WORD_REDUCE_CONV `~(word 1:int64 = word 0)`)] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THENL
     [EXISTS_TAC `Ind`;EXISTS_TAC `Bool`] THEN ASM_REWRITE_TAC[ht_td_seed];
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [ht_td_seed] THEN
    STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`0`;`word 0:int64`];MAP_EVERY EXISTS_TAC [`1`;`word 1:int64`]] THEN
    ASM_REWRITE_TAC[ARITH]]);;

let HT_TD_SEED_HASH = prove
 (`!tc. ht_hash tc (word 0) = 0 /\ ht_hash tc (word 1) = 0`,
  GEN_TAC THEN REWRITE_TAC[ht_hash] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[WORD_AND_0;VAL_WORD_0]);;

let ht_td_seed_words = new_definition
 `ht_td_seed_words tybase tc tbl s <=>
    2 <= tc /\
    read (memory :> bytes64 tybase) s = word 0 /\
    read (memory :> bytes64 (word_add tybase (word 8))) s = word 0 /\
    read (memory :> bytes64 (word_add tybase (word 16))) s = word 1 /\
    read (memory :> bytes64 (word_add tybase (word 24))) s = word 2 /\
    (!d. d < 2 EXP 28 ==> read (memory :> bytes64 (word_add tbl (word(8*d)))) s =
      (if d = 0 then word 12884901892 else word 0))`;;

let HT_COMPACT_SEED = prove
 (`ht_filtered_word [(1,word 1);(0,word 0)] = word 12884901892`,
  REWRITE_TAC[ht_filtered_word;ht_chain_mask;ht_chain_bit;ht_head;SND;FST;ARITH] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV);;

let HT_TD_SEED_WORDS = prove
 (`!tybase tc tbl s. ht_td_seed_words tybase tc tbl s ==>
     ht_dictionary (ht_hash tc) tc tybase tbl (2 EXP 28) [word 1;word 0] s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_seed_words;ht_dictionary;ht_storage;ht_heads;
     HT_CANONICAL;ht_bucket;ht_records;LENGTH;MEM;FILTER;SND;HT_TD_SEED_HASH;
     EQT_ELIM (WORD_REDUCE_CONV `~(word 1:int64 = word 0)`)] THEN
  REWRITE_TAC[ARITH] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  X_GEN_TAC `d:num` THENL
   [ASM_CASES_TAC `0 = d` THEN ASM_REWRITE_TAC[] THENL
     [SUBST_ALL_TAC (SYM (ASSUME `0 = d`)) THEN ASM_REWRITE_TAC[HT_CHAIN_CONS;ht_head;FST;ARITH;WORD_ADD_0];
      ALL_TAC] THEN REWRITE_TAC[ht_chain;ht_links;MEM];
    DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[HT_COMPACT_SEED;HT_FILTER_EMPTY;FST;ARITH] THEN
    ASM_MESON_TAC[ht_head]]);;

let ht_td_blank = new_definition
 `ht_td_blank (ctx,nb,nc,nh,tybase,tc,th,tb,tymax,base,cap,heads,mb,slots) classes s <=>
    ht_name_fields ctx nb nc nh 0 s /\
    ht_type_fields ctx tybase tc th tb tymax 2 0 s /\
    ht_term_fields ctx base cap heads mb slots 0 0 s /\
    ht_clear_heads nh s /\ ht_td_seed_words tybase tc th s /\ ht_clear_heads heads s /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = classes`;;

let HT_TD_SEED = prove
 (`!layout classes s. ht_td_blank layout classes s ==>
    ht_known ht_td_seed (\i:num tm:term. F) layout [] [] s /\
    read (memory :> bytes64 (word_add (FST layout) (word 144))) s = classes`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_td_blank;FST;ht_known;ht_names_store;ht_types_store;
              ht_terms_store;ht_clear_heads] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_SEED_WORDS) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`\i:num x:string. F`;`ht_td_seed`;`\i:num x:term. F`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `[]:int64 list`;
    MAP_EVERY EXISTS_TAC [`[word 1;word 0]:int64 list`;`[]:int64 list`];
    MAP_EVERY EXISTS_TAC [`[]:int64 list`;`[]:int64 list`]] THEN
  ASM_REWRITE_TAC[HT_GRAPH_EMPTY;HT_TD_SEED_GRAPH;HT_DICTIONARY_EMPTY;LENGTH;LE_0;
                  ht_arena;ht_entries;LT;ARITH_RULE `SUC(SUC 0) = 2`] THEN
  MATCH_MP_TAC HT_DAG_EMPTY THEN REWRITE_TAC[HT_TD_SEED_CODES;ht_codes]);;
