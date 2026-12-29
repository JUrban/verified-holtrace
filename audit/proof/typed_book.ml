(* The declaration part of the loop invariant. Witnesses for the old
   type and term codes are local to the current record. The original
   memory ranges, manifest and target vectors remain fixed. *)
needs "../../proof/typed_ranges.ml";;
needs "../../proof/typed_vectors.ml";;
needs "../../proof/typed_axiom.ml";;

let ht_td_fixed = new_definition
 `ht_td_fixed pc ctx root pins axs symbols vr vectors s <=>
    bytes_loaded s (word(pc+18763)) ht_typedgate_mc /\
    read (memory :> bytes64 (word_add ctx (word 368))) s = symbols /\
    ht_pins root pins s /\ ht_xa_views ctx axs s /\ ht_td_vectors vr vectors s`;;

let ht_td_fixed_clear = new_definition
 `ht_td_fixed_clear pc ctx root pins axs vr vectors writes <=>
    ALL (nonoverlapping (word(pc+18763),6957)) writes /\
    ALL (nonoverlapping (word_add ctx (word 368),8)) writes /\
    ht_pins_clear root pins writes /\ ht_xa_safe ctx axs writes /\
    ht_td_vector_clear vr vectors writes`;;

let HT_TD_FIXED_KEEP = prove
 (`!pc ctx root pins axs symbols vr vectors writes s t.
    ht_td_fixed_clear pc ctx root pins axs vr vectors writes /\
    ht_protected writes s t /\ ht_td_fixed pc ctx root pins axs symbols vr vectors s ==>
    ht_td_fixed pc ctx root pins axs symbols vr vectors t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_fixed;ht_td_fixed_clear] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_PINS_KEEP;
    MATCH_MP_TAC HT_XA_VIEWS_KEEP;MATCH_MP_TAC HT_TD_VECTORS_KEEP] THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[HT_TG_LENGTH]);;

let ht_td_table_clear = new_definition
 `ht_td_table_clear ctx rs pin pins writes <=>
    ht_pins_clear pin pins writes /\
    ALLPAIRS nonoverlapping
      (APPEND [(word_add ctx (word 376),8);(word_add ctx (word 384),8);
               (word_add ctx (word 480),8);(word_add ctx (word 488),8);
               (word_add ctx (word 456),24)] rs) writes`;;

let HT_TD_TABLE_KEEP = prove
 (`!ctx ds tms prior rs p q pin pins mark cap writes s t.
    ht_td_table_clear ctx rs pin pins writes /\ ht_protected writes s t /\
    ht_aw_live ctx ds tms prior rs p q pin pins mark cap s ==>
    ht_aw_live ctx ds tms prior rs p q pin pins mark cap t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_table_clear;APPEND;ALLPAIRS;ht_aw_live;ht_ck_tables] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_PINS_KEEP;
    MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `CONS (word_add ctx (word 456):int64,24) rs`;
    MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `rs:(int64#num)list`] THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_B_DIRECTORY_FOOTPRINT;ALLPAIRS;HT_BIJ_FOOTPRINT]);;

let ht_td_book = new_definition
 `ht_td_book a bs layout ind opbase bijbase cap root pins ds tys tms s <=>
    ht_indexed ds /\
    ?p q pin rows rs prior old.
       ht_td_manifest root pins ds pin rows /\
       ht_td_ranges a bs ind opbase bijbase cap ds p q rs /\
       ht_known prior old layout tys tms s /\
       ht_aw_live (FST layout) ds tms prior rs p q pin rows 2 cap s`;;

let ht_td_extra = new_definition
 `ht_td_extra job a bs pc layout ind opbase bijbase cap root pins axs symbols nc vr vectors
      (ds,tys,tms,db:(term list#term)list,labels:(num list)list,req) s <=>
    ht_td_fixed pc (FST layout) root pins axs symbols vr vectors s /\
    ht_td_required job (FST layout) ds vr vectors s /\
    ht_od_table symbols nc (ht_td_env ds) tms s /\
    ht_td_last ds req /\
    ht_td_book a bs layout ind opbase bijbase cap root pins ds tys tms s`;;

let ht_td_clean = new_definition
 `ht_td_clean job ctx ind opbase bijbase cap axs symbols nc vr vectors s <=>
    ht_td_ind ctx opbase bijbase cap ind s /\
    read (memory :> bytes64 (word_add ctx (word 368))) s = symbols /\
    (!j. j <= nc ==> read (memory :> bytes64 (ht_cell symbols j)) s = word 0) /\
    ht_xa_views ctx axs s /\ ht_td_vectors vr vectors s /\
    ht_an_cursor ctx vr (LENGTH (ht_task_vectors job)) s`;;

let HT_TD_BOOK_START = prove
 (`!a bs layout classes ind opbase bijbase cap root pins s.
    1 <= cap /\ cap + 2 < 2 EXP 64 /\ ht_names_ready [] (MAP SND (MAP FST pins)) /\
    ht_td_blank layout classes s /\ ht_td_ind (FST layout) opbase bijbase cap ind s /\
    read (memory :> bytes64 (word_add (FST layout) (word 376))) s = root /\
    read (memory :> bytes64 (word_add (FST layout) (word 384))) s = word(LENGTH pins) /\
    ht_pins root pins s ==>
    ht_td_book a bs layout ind opbase bijbase cap root pins [] [] [] s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_TD_SEED) THEN
  REWRITE_TAC[ht_td_book;HT_INDEXED_EMPTY] THEN
  MAP_EVERY EXISTS_TAC [`opbase:int64`;`bijbase:int64`;`root:int64`;
    `pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`;
    `[(opbase:int64,32);(ind,3)]`;`ht_td_seed`;`\i:num tm:term. F`] THEN
  ASM_SIMP_TAC[HT_TD_MANIFEST_START;HT_TD_RANGES_START;HT_TD_DIRECTORY]);;

let HT_TD_PIN_CLEAR = prove
 (`!root pins ds pin rest writes.
    ht_td_manifest root pins ds pin rest /\ ht_pins_clear root pins writes ==>
    ht_pins_clear pin rest writes`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_manifest;ht_pins_clear] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun h -> if is_eq(concl h) && is_var(lhs(concl h)) &&
    fst(dest_var(lhs(concl h))) = "pins" then SUBST_ALL_TAC h else failwith "pins") THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ht_pin_at] THEN MATCH_MP_TAC HT_CURSOR_SUB THEN
    EXISTS_TAC `48*LENGTH(APPEND pre rest:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;LEFT_ADD_DISTRIB;LE_REFL] THEN
    ASM_REWRITE_TAC[GSYM LEFT_ADD_DISTRIB;GSYM LENGTH_APPEND];
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `LENGTH(pre:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)+i`) THEN
    ASM_REWRITE_TAC[EL_APPEND;LENGTH_APPEND;LT_ADD_LCANCEL;ADD_SUB2;
      ARITH_RULE `~(m + i < m)`]]);;

let ht_td_arrays = new_definition
 `ht_td_arrays a bs ind opbase bijbase cap =
   [(a,LENGTH(bs:byte list));(ind,3);
    (word_sub opbase (word(32*(cap-1))):int64,32*cap);
    (word_sub bijbase (word(64*cap)),64*cap)]`;;

let HT_TD_BACK_SUB = prove
 (`!writes:(int64#num)list. !p n m b size len.
    word_add p (word n) = b /\ n <= m /\ (m-n)+len <= size /\
    ALL (nonoverlapping (word_sub b (word m),size)) writes ==>
    ALL (nonoverlapping (p,len)) writes`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`writes:(int64#num)list`;`word_sub b (word m):int64`;`size:num`;
      `m-n:num`;`len:num`] HT_CURSOR_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `word_add (word_sub b (word m)) (word(m-n)):int64 = p`
   (fun h -> REWRITE_TAC[h]) THEN
  SUBGOAL_THEN `word n:int64 = word_sub (word m) (word(m-n))` ASSUME_TAC THENL
   [SUBGOAL_THEN `word m:int64 = word(n+(m-n))` MP_TAC THENL
     [AP_TERM_TAC THEN ASM_ARITH_TAC;REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE];ALL_TAC] THEN
  FIRST_X_ASSUM (fun h -> if is_eq(concl h) && rhs(concl h) = `b:int64` then
    SUBST1_TAC(SYM h) else failwith "base") THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let HT_TD_SPAN_CLEAR = prove
 (`!a bs ind opbase bijbase cap ds p q rs writes.
    ht_td_ranges a bs ind opbase bijbase cap ds p q rs /\
    ALLPAIRS nonoverlapping (ht_td_arrays a bs ind opbase bijbase cap) writes ==>
    ALLPAIRS nonoverlapping rs writes`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_arrays;ht_td_ranges;LET_DEF;LET_END_DEF;ALLPAIRS] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_td_span;ALLPAIRS] THEN
  CONJ_TAC THEN MATCH_MP_TAC HT_TD_BACK_SUB THENL
   [MAP_EVERY EXISTS_TAC [`32*LENGTH(FILTER ht_subset_entry ds)`;`32*(cap-1)`;`opbase:int64`;`32*cap`];
    MAP_EVERY EXISTS_TAC [`64*LENGTH(FILTER ht_subset_entry ds)`;`64*cap`;`bijbase:int64`;`64*cap`]] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let ht_td_book_clear = new_definition
 `ht_td_book_clear a bs layout ind opbase bijbase cap root pins writes <=>
    ht_known_clear layout writes /\ ht_pins_clear root pins writes /\
    ALLPAIRS nonoverlapping (ht_td_arrays a bs ind opbase bijbase cap) writes /\
    ALLPAIRS nonoverlapping
      [(word_add (FST layout) (word 376),8);(word_add (FST layout) (word 384),8);
       (word_add (FST layout) (word 480),8);(word_add (FST layout) (word 488),8);
       (word_add (FST layout) (word 456),24)] writes`;;

let HT_TD_BOOK_KEEP = prove
 (`!a bs layout ind opbase bijbase cap root pins ds tys tms s t writes.
    ht_td_book_clear a bs layout ind opbase bijbase cap root pins writes /\
    ht_protected writes s t /\ ht_td_book a bs layout ind opbase bijbase cap root pins ds tys tms s
    ==> ht_td_book a bs layout ind opbase bijbase cap root pins ds tys tms t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_book;ht_td_book_clear] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC
   [`p:int64`;`q:int64`;`pin:int64`;mk_var("rows",type_of ht_nm_pins);
    `rs:(int64#num)list`;`prior:num->type->bool`;`old:num->term->bool`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_KNOWN_KEEP THEN MAP_EVERY EXISTS_TAC
     [`s:x86state`;`writes:(int64#num)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC HT_TD_TABLE_KEEP THEN MAP_EVERY EXISTS_TAC
    [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[ht_td_table_clear] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_TD_SPAN_CLEAR (CONJ h k)))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_TD_PIN_CLEAR (CONJ h k)))) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ALLPAIRS]) THEN ASM_REWRITE_TAC[APPEND;ALLPAIRS]);;

let ht_td_extra_clear = new_definition
 `ht_td_extra_clear a bs pc layout ind opbase bijbase cap root pins axs symbols nc vr vectors writes <=>
    ht_td_fixed_clear pc (FST layout) root pins axs vr vectors writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 496),16)) writes /\
    ALL (nonoverlapping (symbols,8*SUC nc)) writes /\
    ht_td_book_clear a bs layout ind opbase bijbase cap root pins writes`;;

let HT_TD_EXTRA_KEEP = prove
 (`!a bs pc layout ind opbase bijbase cap root pins axs symbols nc vr vectors st s t writes.
    ht_td_extra_clear a bs pc layout ind opbase bijbase cap root pins axs symbols nc vr vectors writes /\
    ht_protected writes s t /\
    ht_td_extra job a bs pc layout ind opbase bijbase cap root pins axs symbols nc vr vectors st s
    ==> ht_td_extra job a bs pc layout ind opbase bijbase cap root pins axs symbols nc vr vectors st t`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_extra_clear;ht_td_extra] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_TD_FIXED_KEEP THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`];
    MATCH_MP_TAC HT_TD_REQUIRED_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`writes:(int64#num)list`];
    MATCH_MP_TAC HT_OD_PRESERVE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC `writes:(int64#num)list`;
    MATCH_MP_TAC HT_TD_BOOK_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`writes:(int64#num)list`]] THEN
  ASM_REWRITE_TAC[]);;

let HT_TD_EXTRA_START = prove
 (`!a bs pc layout classes ind opbase bijbase cap root pins axs symbols nc vr vectors s.
    1 <= cap /\ cap + 2 < 2 EXP 64 /\ ht_names_ready [] (MAP SND (MAP FST pins)) /\
    ht_td_words vectors = (ht_task_vectors job) /\
    ht_td_blank layout classes s /\ bytes_loaded s (word(pc+18763)) ht_typedgate_mc /\
    read (memory :> bytes64 (word_add (FST layout) (word 376))) s = root /\
    read (memory :> bytes64 (word_add (FST layout) (word 384))) s = word(LENGTH pins) /\
    ht_pins root pins s /\
    ht_td_clean job (FST layout) ind opbase bijbase cap axs symbols nc vr vectors s ==>
    ht_td_extra job a bs pc layout ind opbase bijbase cap root pins axs symbols nc vr vectors ht_full_initial s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_clean] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_full_initial;ht_td_extra;ht_td_fixed;ht_td_env;ht_td_last;distinctness "ht_request"] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_TD_REQUIRED_START;
    MATCH_MP_TAC HT_OD_EMPTY;
    MATCH_MP_TAC HT_TD_BOOK_START THEN EXISTS_TAC `classes:int64`] THEN ASM_REWRITE_TAC[]);;
