(* Each checked instruction table determines a realizable interval
   of triples. The proof uses the defining equations from rq_link.ml.
   It checks the indices and field widths, including all call targets. *)
needs "../../proof/goals_machine.ml";;

let ht_row_fit = new_definition
 `ht_row_fit (a,b,c) <=> a < 65536 /\ b < 65536 /\ c < 65536`;;

let ht_row_span = new_definition
 `ht_row_span l h p <=>
    ?c:num->num#num#num.
      (!i. ht_row_fit (c i)) /\
      (!d. p d <=> !i. l <= i /\ i < h ==> d i = c i)`;;

let HT_ROW_ONE = prove
 (`!i h x. i+1 = h /\ ht_row_fit x ==> ht_row_span i h (\d. d i = x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_row_span] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  EXISTS_TAC `\i:num. x:num#num#num` THEN
  ASM_REWRITE_TAC[ARITH_RULE `l <= j /\ j < l+1 <=> j=l`;FORALL_UNWIND_THM2]);;

let HT_ROW_JOIN = prove
 (`!l m h p q. l <= m /\ m <= h /\ ht_row_span l m p /\ ht_row_span m h q ==>
    ht_row_span l h (\d. p d /\ q d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_row_span] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num->num#num#num` STRIP_ASSUME_TAC)
                     (X_CHOOSE_THEN `b:num->num#num#num` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `\i:num. if i < m then (a:num->num#num#num) i else b i` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_TAC THEN CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THEN TRY ASM_ARITH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* Cache the primitive clauses and numeric syntax outside the loop.
   Every parent checks the shared endpoint and combines two intervals. *)
let ht_image_span name =
  let def = find (fun th -> try fst(dest_const(lhs(concl th))) = name
                            with Failure _ -> false) (definitions()) in
  let specialize th =
    let vs,_ = strip_forall(concl th) and clause = SPEC_ALL th in
    fun xs -> INST (zip xs vs) clause in
  let field = specialize ht_row_fit and join = specialize HT_ROW_JOIN and one = specialize HT_ROW_ONE in
  let lt = `(<):num->num->bool` and le_op = `(<=):num->num->bool`
  and plus = `(+):num->num->num` and unit_num = `1` and limit = `65536` in
  let fits = Hashtbl.create 500 in
  let short n =
    try Hashtbl.find fits n with Not_found ->
    let th = EQT_ELIM(NUM_LT_CONV(mk_comb(mk_comb(lt,n),limit))) in
    Hashtbl.add fits n th; th in
  let le a b = EQT_ELIM(NUM_LE_CONV(mk_comb(mk_comb(le_op,a),b))) in
  let rec span tm =
    if is_conj tm then
      let l,m,x = span(lhand tm) and m',h,y = span(rand tm) in
      if m <> m' then failwith "ht_image_span: row order" else
      let rule = join [l;m;h;rand(concl x);rand(concl y)] in
      let th = MP rule (CONJ (le l m) (CONJ (le m h) (CONJ x y))) in
      l,h,CONV_RULE (RAND_CONV(ABS_CONV(BINOP_CONV BETA_CONV))) th
    else
      let i = rand(lhs tm) and row = rhs tm in
      let a,bc = dest_pair row in let b,c = dest_pair bc in
      let fit = EQ_MP (SYM(field [a;b;c])) (CONJ (short a) (CONJ (short b) (short c))) in
      let inc = NUM_ADD_CONV(mk_comb(mk_comb(plus,i),unit_num)) in
      let h = rhs(concl inc) in
      i,h,MP (one [i;h;row]) (CONJ inc fit) in
  let _,_,th = span(body(rhs(concl def))) in
  EQ_MP (AP_TERM (rator(concl th)) (SYM def)) th;;

let HT_ROW_AGREE = prove
 (`!n p c d. ht_row_span 0 n p /\ p c /\ (!i. i < n ==> d i = c i) ==> p d`,
  REWRITE_TAC[ht_row_span;LE_0] THEN MESON_TAC[]);;

let HT_ROW_EXISTS = prove
 (`!n p. ht_row_span 0 n p ==> ?c. p c /\ !i. ht_row_fit (c i)`,
  REWRITE_TAC[ht_row_span] THEN MESON_TAC[]);;

let HT_ROW_READ = prove
 (`!w s u t i j. ht_protected w s u /\ ALL (nonoverlapping (t,8*9775)) w /\
     i < 9775 /\ j <= 4 ==>
     read (bytes16 (word_add t (word(8*i+j)))) (read memory u) =
     read (bytes16 (word_add t (word(8*i+j)))) (read memory s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_protected;bytes16;READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM ALL_MEM]) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `x:int64#num`) THEN ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC (ISPEC `x:int64#num` (cases "prod")) THEN
  STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_ROW_KEEP = prove
 (`!n p w s u t. ht_row_span 0 n p /\ n <= 9775 /\
    ht_protected w s u /\ ALL (nonoverlapping (t,8*9775)) w /\
    p (rq_decode_row t (read memory s)) ==> p (rq_decode_row t (read memory u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_ROW_AGREE THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`rq_decode_row t (read memory s)`] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[rq_decode_row;PAIR_EQ] THEN REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
  FIRST [MATCH_MP_TAC HT_ROW_READ;
    MATCH_MP_TAC (REWRITE_RULE[ADD_CLAUSES] (ISPECL
     [`w:(int64#num)list`;`s:x86state`;`u:x86state`;`t:int64`;`i:num`;`0`] HT_ROW_READ))] THEN
  TRY (EXISTS_TAC `w:(int64#num)list`) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_ROW_HALF = prove
 (`!s p a. a < 65536 /\ ht_input s p (bytelist_of_num 2 a)
      ==> val(read (bytes16 p) (read memory s)) = a`,
  REWRITE_TAC[ht_input;bytelist;READ_COMPONENT_COMPOSE;through;read;
              LENGTH_BYTELIST_OF_NUM;BYTES16_WBYTES;VAL_READ_WBYTES;DIMINDEX_16;ARITH] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o AP_TERM `num_of_bytelist`)) THEN
  REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT;CONV_RULE NUM_REDUCE_CONV (ISPECL [`p:int64`;`2`] READ_BYTES_BOUND)]);;

let ht_row_bytes = new_definition
 `ht_row_bytes (a,b,c) = APPEND (bytelist_of_num 2 a)
     (APPEND (bytelist_of_num 2 b) (APPEND (bytelist_of_num 2 c) [word 0;word 0]))`;;

let HT_ROW_BYTES = prove
 (`!x. LENGTH(ht_row_bytes x) = 8`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_row_bytes;LENGTH_APPEND;LENGTH_BYTELIST_OF_NUM;LENGTH;ARITH]);;

let HT_ROW_DECODE = prove
 (`!x s t i. ht_row_fit x /\ ht_input s (word_add t (word(8*i))) (ht_row_bytes x)
      ==> rq_decode_row t (read memory s) i = x`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_row_fit;ht_row_bytes;HT_INPUT_APPEND;LENGTH_BYTELIST_OF_NUM;
      rq_decode_row;PAIR_EQ;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC;ARITH] THEN
  MESON_TAC[HT_ROW_HALF]);;

let HT_ROW_LIST = prove
 (`!n c. (!i. ht_row_fit (c i)) ==>
    ?bs. LENGTH bs = 8*n /\
      !s t. ht_input s t bs ==> !i. i < n ==> rq_decode_row t (read memory s) i = c i`,
  INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THENL
   [EXISTS_TAC `[]:byte list` THEN REWRITE_TAC[LENGTH;ARITH;LT];
    FIRST_X_ASSUM (MP_TAC o SPEC `c:num->num#num#num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `bs:byte list` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `APPEND bs (ht_row_bytes ((c:num->num#num#num) n))` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;HT_ROW_BYTES;MULT_CLAUSES;ADD_AC;HT_INPUT_APPEND] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN REWRITE_TAC[LT] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
     [MATCH_MP_TAC HT_ROW_DECODE THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]]]);;

let HT_ROW_IMAGE = prove
 (`!n p. ht_row_span 0 n p ==>
     ?bs. LENGTH bs = 8*n /\ !s t. ht_input s t bs ==> p(rq_decode_row t (read memory s))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(MATCH_MP HT_ROW_EXISTS th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num#num#num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`n:num`;`c:num->num#num#num`] HT_ROW_LIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:byte list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `bs:byte list` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HT_ROW_AGREE THEN MAP_EVERY EXISTS_TAC [`n:num`;`c:num->num#num#num`] THEN
  ASM_SIMP_TAC[]);;

let HT_SHEET_ROWS = ht_image_span "ht_echo_image";;
let HT_GENERAL_ROWS = ht_image_span "rq_image";;
