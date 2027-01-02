(* The two loops and every nested call see the same book, nodes and
   code. Their stack counters are represented by zero-extended dwords. *)
needs "../../proof/bin_capture_search.ml";;

let ht_cp_count = new_definition
 `ht_cp_count n:int64 = word_zx (word n:int32)`;;

let HT_CP_COUNT = prove
 (`!n. n <= 65536 ==> ht_cp_count n = word n`,
  REWRITE_TAC[ht_cp_count;word_zx] THEN SIMP_TAC[HT_MM_LENGTH]);;

let HT_CP_NEXT = prove
 (`!n. SUC n <= 65536 ==>
     ht_cp_count (SUC n) = word_add (ht_cp_count n) (word 1) /\
     ~(word_add (ht_cp_count n) (word 1) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `n <= 65536 /\ n <= 134217728` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[HT_CP_COUNT;HT_MT_DEPTH] THEN REWRITE_TAC[GSYM WORD_ADD;ADD1]);;

let ht_cp_state = new_definition
 `ht_cp_state stack nodes ctx work s t <=>
    read RSP t = stack /\ read RDI t = nodes /\ read RSI t = ctx /\ read R9 t = work /\
    ht_bin_preserve (ht_abs_scratch stack work) s t`;;

let ht_cp_context = new_definition
 `ht_cp_context pc stack nodes ctx work st mask es bits live g var b K <=>
    ht_cp_space pc stack nodes ctx work /\ ht_seek_ids live g var /\
    (!j. live j ==> val j < 134217728) /\ (!j. live j ==> ~(j = word 0)) /\
    ht_mb_valid es bits mask live g b /\
    (!s. K s ==>
       bytes_loaded s (word pc) ht_bin_capture_mc /\
       read RSP s = stack /\ read RDI s = nodes /\ read RSI s = ctx /\ read R9 s = work /\
       ht_seek_store nodes bits live g var s /\ ht_mm_mem ctx st mask b s) /\
    (!s t. K s /\ ht_cp_keep stack work s t ==> K t)`;;

let HT_CP_CONTEXT = prove
 (`!pc stack nodes ctx work st mask es bits live g var b s.
    ht_cp_space pc stack nodes ctx work /\ ht_seek_ids live g var /\
    (!j. live j ==> val j < 134217728) /\ (!j. live j ==> ~(j = word 0)) /\
    ht_mb_valid es bits mask live g b /\
    bytes_loaded s (word pc) ht_bin_capture_mc /\
    ht_seek_store nodes bits live g var s /\ ht_mm_mem ctx st mask b s
    ==> ht_cp_context pc stack nodes ctx work st mask es bits live g var b
          (ht_cp_state stack nodes ctx work s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_cp_context;ht_cp_state] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN HT_BIN_HAVE HT_CP_MEMORY THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_MM_MEM_KEEP THEN
    MAP_EVERY EXISTS_TAC [`ht_abs_scratch stack work`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_cp_space;ALLPAIRS];
    REWRITE_TAC[ht_cp_keep] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_BIN_PRESERVE_JOIN]]);;

let HT_CP_STEP = prove
 (`!pc stack nodes ctx work st mask es bits live g var b K s t.
    ht_cp_context pc stack nodes ctx work st mask es bits live g var b K /\
    K s /\ ht_cp_regs s t ==> K t`,
  REWRITE_TAC[ht_cp_context] THEN MESON_TAC[HT_CP_REGS]);;

let HT_CP_PASSED = prove
 (`!es bits mask live g b i.
    ht_mb_valid es bits mask live g b /\ MEM i (ht_mb_passed b) ==> live i`,
  REWRITE_TAC[ht_mb_valid] THEN MESON_TAC[]);;

let HT_CP_BOUND = prove
 (`!es bits mask live g b i.
    ht_mb_valid es bits mask live g b /\ MEM i (ht_mb_bound b)
    ==> live i /\ live (ht_mb_map b i) /\ ~(ht_mb_map b i = word 0)`,
  REWRITE_TAC[ht_mb_valid] THEN MESON_TAC[]);;

let ht_cp_unpack =
  ht_mt_reg `ht_cp_context` (fun th ->
    let all = CONJUNCTS(REWRITE_RULE[ht_cp_context] th) in
    MAP_EVERY ASSUME_TAC all THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP(el 5 all))) THEN ht_mt_fields;;

let ht_cp_args =
 [`pc:num`;`stack:int64`;`nodes:int64`;`ctx:int64`;`work:int64`];;
let ht_cp_graph =
 [`bits:string->ht_plain_type->num`;`live:int32->bool`;`g:int32->ht_plain_tm`;
  `var:string->ht_plain_type->int32`];;
