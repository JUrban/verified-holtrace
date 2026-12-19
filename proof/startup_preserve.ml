(* The context gaps are the type count, class pointer, operator count
   and marker. All four are outputs of the starter. *)
needs "../../proof/startup_code.ml";;
needs "../../proof/typed_instance.ml";;

let ht_start_static = new_definition
 `ht_start_static i <=>
    i+8 <= 40 \/ 48 <= i /\ i+8 <= 144 \/
    152 <= i /\ i+8 <= 464 \/ 480 <= i /\ i+8 <= 512`;;

let ht_start_ctx = new_definition
 `ht_start_ctx ctx writes <=>
    !i. ht_start_static i ==> ALL (nonoverlapping (word_add ctx (word i):int64,8)) writes`;;

let HT_START_CTX = prove
 (`!ctx writes s t. ht_start_ctx ctx writes /\ ht_protected writes s t ==>
    read (memory :> bytes64 ctx) t = read (memory :> bytes64 ctx) s /\
    !i. ht_start_static i ==>
       read (memory :> bytes64 (word_add ctx (word i))) t =
       read (memory :> bytes64 (word_add ctx (word i))) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_start_ctx] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(q ==> p) /\ q ==> p /\ q`) THEN CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ht_start_static;WORD_ADD_0;ARITH];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_WORD_FRAME THEN
    MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_SIMP_TAC[]]);;

let HT_START_ZERO = prove
 (`!writes s t tbl n. ht_protected writes s t /\
    ALL (nonoverlapping (tbl,8*n)) writes ==>
    !i. i < n ==>
        read (memory :> bytes64 (word_add tbl (word(8*i)))) t =
        read (memory :> bytes64 (word_add tbl (word(8*i)))) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_PROTECTED_WORDS) THEN
  REWRITE_TAC[ht_same_words] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let HT_START_HEADS = prove
 (`!writes s t tbl. ht_protected writes s t /\
    ALL (nonoverlapping (tbl,8 * 2 EXP 24)) writes /\ ht_clear_heads tbl s ==>
    ht_clear_heads tbl t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_clear_heads] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun h -> FIRST_ASSUM(fun k -> ASSUME_TAC(MATCH_MP HT_START_ZERO (CONJ h k)))) THEN
  ASM_SIMP_TAC[]);;

let HT_START_PROJECTION = prove
 (`!writes s t p cap base tbl masks cache wire limit.
    ht_protected writes s t /\ ALL (nonoverlapping (p,64)) writes /\
    ALL (nonoverlapping (tbl,8 * 2 EXP 24)) writes /\
    ht_projection_blank (p,cap,base,tbl,masks,cache,wire,limit) s ==>
    ht_projection_blank (p,cap,base,tbl,masks,cache,wire,limit) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_projection_blank] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun h -> FIRST_ASSUM(fun k ->
    let th = MATCH_MP HT_PROTECTED_WORDS (CONJ h k) in
    if not (vfree_in `p:int64` (concl th)) then failwith "pool" else
    let eq = REWRITE_RULE[ht_same_words] th in
    ASSUME_TAC eq THEN ASSUME_TAC(REWRITE_RULE[WORD_ADD_0;ARITH] (SPEC `0` eq)))) THEN
  ASM_SIMP_TAC[ARITH] THEN MATCH_MP_TAC HT_START_HEADS THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let ht_start_tail = new_definition
 `ht_start_tail tbl s <=>
    !i. i < 2 EXP 24 - 1 ==> read (memory :> bytes64
        (word_add (word_add tbl (word 8)) (word(8*i)))) s = word 0`;;

let HT_START_TAIL = prove
 (`!writes s t tbl. ht_protected writes s t /\
    ALL (nonoverlapping (word_add tbl (word 8),8 * (2 EXP 24 - 1))) writes /\
    ht_start_tail tbl s ==> ht_start_tail tbl t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_start_tail] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun h -> FIRST_ASSUM(fun k -> ASSUME_TAC(MATCH_MP HT_START_ZERO (CONJ h k)))) THEN
  ASM_SIMP_TAC[]);;

let ht_start_blank = new_definition
 `ht_start_blank (ctx,nb,nc,nh,tybase,tc,tbl,tb,tymax,base,cap,heads,mb,slots)
       cells ends room limit pool arena count lb lc lh ids s <=>
    ht_ev_blank ctx lb lc lh ids s /\
    ht_name_fields ctx nb nc nh 0 s /\
    2 <= tc /\ read (memory :> bytes64 (word_add ctx (word 32))) s = tybase /\
    read (memory :> bytes64 (word_add ctx (word 48))) s = word tc /\
    read (memory :> bytes64 (word_add ctx (word 56))) s = tbl /\
    read (memory :> bytes64 (word_add ctx (word 96))) s = tb /\
    read (memory :> bytes64 (word_add ctx (word 104))) s = word 0 /\
    read (memory :> bytes64 (word_add ctx (word 112))) s = word tymax /\
    ht_term_fields ctx base cap heads mb slots 0 0 s /\
    ht_clear_heads nh s /\ ht_start_tail tbl s /\ ht_clear_heads heads s /\
    read (memory :> bytes64 (word_add ctx (word 152))) s = word 0 /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word 0 /\
    room <= 2 EXP 61 /\ limit < 2 EXP 61 /\
    read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
    read (memory :> bytes64 (word_add ctx (word 192))) s = word room /\
    read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
    read (memory :> bytes64 (word_add ctx (word 208))) s = word limit /\
    read (memory :> bytes64 ends) s = word 0 /\ ht_projection_blank pool s /\
    read (memory :> bytes64 (word_add ctx (word 288))) s = arena /\
    read (memory :> bytes64 (word_add ctx (word 296))) s = word count`;;

let ht_start_buffers = new_definition
 `ht_start_buffers (ctx,nb,nc,nh,tybase,tc,tbl,tb,tymax,base,cap,heads,mb,slots)
       ends (p,u,v,ptbl,masks,cache,wire,limit) lh writes <=>
    ht_start_ctx ctx writes /\
    ALL (nonoverlapping (ends:int64,8)) writes /\
    ALL (nonoverlapping (p:int64,64)) writes /\
    ALL (nonoverlapping (nh:int64,8 * 2 EXP 24)) writes /\
    ALL (nonoverlapping (heads:int64,8 * 2 EXP 24)) writes /\
    ALL (nonoverlapping (lh:int64,8 * 2 EXP 24)) writes /\
    ALL (nonoverlapping (ptbl:int64,8 * 2 EXP 24)) writes /\
    ALL (nonoverlapping (word_add tbl (word 8),8 * (2 EXP 24 - 1))) writes`;;

let HT_START_CONTEXT_TAC =
  FIRST_ASSUM(fun h -> FIRST_ASSUM(fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_START_CTX (CONJ h k)))) THEN
  ASM_SIMP_TAC[ht_start_static;ARITH];;

let HT_START_BLANK = prove
 (`!layout cells ends room limit pool arena count lb lc lh ids writes s t.
    ht_protected writes s t /\ ht_start_buffers layout ends pool lh writes /\
    ht_start_blank layout cells ends room limit pool arena count lb lc lh ids s ==>
    ht_start_blank layout cells ends room limit pool arena count lb lc lh ids t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_start_buffers;ht_start_blank;ht_ev_blank;
    ht_name_fields;ht_term_fields;ht_label_fields] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN HT_START_CONTEXT_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC HT_START_PROJECTION;MATCH_MP_TAC HT_START_TAIL;
         MATCH_MP_TAC HT_START_HEADS;MATCH_MP_TAC HT_WORD_FRAME] THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let ht_start_catalog = new_definition
 `ht_start_catalog job ctx op bijbase size axs symbols nc vr vectors s <=>
    read (memory :> bytes64 (word_add ctx (word 456))) s = op /\
    read (memory :> bytes64 (word_add ctx (word 480))) s = bijbase /\
    read (memory :> bytes64 (word_add ctx (word 488))) s = word size /\
    read (memory :> bytes64 (word_add ctx (word 368))) s = symbols /\
    (!j. j <= nc ==> read (memory :> bytes64 (ht_cell symbols j)) s = word 0) /\
    ht_xa_views ctx axs s /\ ht_td_vectors vr vectors s /\
    ht_an_cursor ctx vr (LENGTH (ht_task_vectors job)) s`;;

let ht_start_views = new_definition
 `ht_start_views ctx axs symbols nc vr vectors writes <=>
    ht_start_ctx ctx writes /\ ht_xa_safe ctx axs writes /\
    ht_td_vector_clear vr vectors writes /\
    ALL (nonoverlapping (symbols:int64,8 * SUC nc)) writes`;;

let HT_START_CATALOG = prove
 (`!job ctx op bijbase size axs symbols nc vr vectors writes s t.
    ht_protected writes s t /\ ht_start_views ctx axs symbols nc vr vectors writes /\
    ht_start_catalog job ctx op bijbase size axs symbols nc vr vectors s ==>
    ht_start_catalog job ctx op bijbase size axs symbols nc vr vectors t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_start_views;ht_start_catalog;ht_an_cursor;ht_cell;
    GSYM LT_SUC_LE] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun h -> FIRST_ASSUM(fun k -> ASSUME_TAC(MATCH_MP HT_START_ZERO (CONJ h k)))) THEN
  HT_START_CONTEXT_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_XA_VIEWS_KEEP;MATCH_MP_TAC HT_TD_VECTORS_KEEP] THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let HT_START_CLEAN = prove
 (`!job ctx op bijbase size axs symbols nc vr vectors classes tybase tbl s.
    ht_start_catalog job ctx op bijbase size axs symbols nc vr vectors s /\
    ht_started classes ctx tybase tbl op s /\ bytes_loaded s classes ht_start_data ==>
    ht_td_clean job ctx (word_add classes (word 512)) op bijbase size axs symbols nc vr vectors s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_start_catalog;ht_started] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HT_START_DATA) THEN ASM_REWRITE_TAC[ht_td_clean;ht_td_ind]);;

let HT_START_HEAD_WORDS = prove
 (`!tbl v s. read (memory :> bytes64 tbl) s = v /\ ht_start_tail tbl s ==>
     !d. d < 2 EXP 24 ==> read (memory :> bytes64 (word_add tbl (word(8*d)))) s =
           (if d = 0 then v else word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_start_tail] THEN STRIP_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[NOT_SUC;MULT_CLAUSES;WORD_ADD_0;
    ARITH_RULE `8*d+8 = 8+8*d`;WORD_ADD;WORD_ADD_ASSOC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let ht_start_mapping = new_definition
 `ht_start_mapping (ctx,nb,nc,nh,tybase,tc,tbl,tb,tymax,base,cap,heads,mb,slots) t h <=>
    t = tybase /\ h = tbl`;;

let HT_START_RESET = prove
 (`!layout cells ends room limit pool arena count lb lc lh ids classes tybase tbl op s.
    ht_start_blank layout cells ends room limit pool arena count lb lc lh ids s /\
    ht_start_mapping layout tybase tbl /\
    ht_started classes (FST layout) tybase tbl op s /\ bytes_loaded s classes ht_start_data ==>
    ht_td_reset layout classes cells ends room limit pool arena count lb lc lh ids s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_start_blank;ht_start_mapping;ht_started;FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HT_START_DATA) THEN
  ASM_REWRITE_TAC[ht_td_reset;ht_td_blank;ht_type_fields;ht_td_seed_words] THEN
  MATCH_MP_TAC HT_START_HEAD_WORDS THEN ASM_REWRITE_TAC[]);;
