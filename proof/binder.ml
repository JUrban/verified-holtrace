(* The tag check applies to pure syntax. The named context additionally
   needs to distinguish user variables from tagged definitions. *)
needs "../../proof/declaration.ml";;

let HT_TERM_READ = prove
 (`!names types nodes ts i v hash base s.
    ht_dag names types nodes ts /\ nodes i v /\ ht_storage hash ts base s
    ==> ht_key names types nodes
      (read (memory :> bytes64 (word_add base (word(16*(i-1))))) s) v`,
  REWRITE_TAC[ht_dag] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`i:num`;`v:term`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[SUC_SUB1] THEN
  ASM_MESON_TAC[HT_RECORD_READ]);;

let HT_TERM_TAG = prove
 (`!tag a b. tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31 ==>
     (val(word_ushr (ht_pack tag a b) 62) = 0 <=> tag = 0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VAL_WORD_USHR;HT_PACK_VAL] THEN
  SIMP_TAC[DIV_EQ_0;ARITH_RULE `~(2 EXP 62 = 0)`] THEN ASM_ARITH_TAC);;

let HT_VAR_SHAPE = prove
 (`!v names types nodes tag a b.
     ht_shape names types nodes v tag a b ==>
     (tag = 0 <=> ?s ty. v = Var s ty)`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_shape;term_INJ;term_DISTINCT] THEN MESON_TAC[ARITH_EQ]);;

let HT_VAR_READ = prove
 (`!names types nodes ts i v hash base s.
    ht_dag names types nodes ts /\ nodes i v /\ ht_storage hash ts base s
    ==> (val(word_ushr
      (read (memory :> bytes64 (word_add base (word(16*(i-1))))) s) 62) = 0 <=>
         ?n ty. v = Var n ty)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_TERM_READ) THEN
  REWRITE_TAC[ht_key] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HT_TERM_TAG] THEN ASM_MESON_TAC[HT_VAR_SHAPE]);;

let ht_abs_decl = new_definition
 `ht_abs_decl v b ty =
    ht_bind (ht_binder v b) (\tm. if tm has_type ty then SOME tm else NONE)`;;

let HT_ABS_PARSE = prove
 (`!tys tms xs. ht_read_tmline tys tms (CONS 102 xs) =
    ht_bind (ht_read_args (LENGTH tys) (LENGTH tms) xs)
      (\p. ht_abs_decl (EL (FST(SND p)) tms) (EL (SND(SND p)) tms) (EL (FST p) tys))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC (prove
   (`!x y:A option. (!v. x = SOME v <=> y = SOME v) ==> x = y`,
    MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
     [MATCH_MP_TAC option_INDUCT; GEN_TAC THEN MATCH_MP_TAC option_INDUCT] THEN
    MESON_TAC[option_DISTINCT])) THEN
  REWRITE_TAC[HT_READ_TMLINE;ht_tmline;CONS_11;ht_abs_decl;HT_BIND;HT_BINDER;EXISTS_PAIR_THM;
              HT_READ_ARGS;LET_DEF;LET_END_DEF;HT_OPTION_GUARD;option_INJ;
              GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2;ARITH_EQ] THEN
  MESON_TAC[]);;

let HT_ABS_TYPE = prove
 (`!v b ty. welltyped b ==>
     (~(ht_abs_decl v b ty = NONE) <=>
         ty = Fun (typeof v) (typeof b) /\ (?n u. v = Var n u))`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_abs_decl;ht_binder;ht_bind;term_INJ;term_DISTINCT;
              GSYM HT_HAS_TYPE;typeof;ht_wt;GSYM HT_WT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN ASM_MESON_TAC[]);;

let HT_ABS_KEY = prove
 (`!names types nodes ts i j v b ty tm.
    ht_dag names types nodes ts /\ LENGTH ts < 2 EXP 31 /\
    nodes i v /\ nodes j b /\ ht_abs_decl v b ty = SOME tm ==>
    tm has_type ty /\ ht_key names types nodes (ht_pack 3 i j) tm`,
  REWRITE_TAC[HT_DAG_GRAPH;ht_abs_decl;HT_BIND;HT_BINDER;HT_OPTION_GUARD;option_INJ;
              GSYM HT_HAS_TYPE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < 2 EXP 31 /\ j < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_key] THEN CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN MAP_EVERY EXISTS_TAC [`3`;`i:num`;`j:num`] THEN
  ASM_MESON_TAC[ht_shape;ARITH_RULE `3 < 4`]);;

let HT_DECL_OUTPUT = prove
 (`!names types nodes ts ty y r k base heads cap s.
    ht_dag names types nodes ts /\ types y ty /\ y < 2 EXP 31 /\
    (!tm. r = SOME tm ==> tm has_type ty /\ ht_key names types nodes k tm) /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\ read RDX s = word y /\
    ht_intern_result ht_hash ts base heads (2 EXP 24)
       (if ~(r = NONE) then ht_intern ht_hash cap ts k else NONE) s
    ==> ht_comb_post names types nodes ts r cap base heads s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(read RDX s) = y` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `r:term option = NONE` THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `r:term option = NONE`;ht_intern_result]) THEN
    ASM_REWRITE_TAC[ASSUME `r:term option = NONE`;ht_comb_post;VAL_WORD_0;ht_dictionary] THEN ASM_MESON_TAC[ht_dag];
    ALL_TAC] THEN
  SUBGOAL_THEN `?tm. r = SOME (tm:term)` (X_CHOOSE_TAC `tm:term`) THENL
   [UNDISCH_TAC `~(r:term option = NONE)` THEN SPEC_TAC (`r:term option`,`r:term option`) THEN
    MATCH_MP_TAC option_INDUCT THEN MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `tm:term`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
      `ts:int64 list`;`ht_hash:int64->num`;`cap:num`;`k:int64`;`tm:term`;
      `base:int64`;`heads:int64`;`2 EXP 24`;`s:x86state`] HT_DAG_INTERN_POST) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~(r:term option = NONE)`]) THEN
  ASM_REWRITE_TAC[ht_comb_post] THEN
  ASM_CASES_TAC `val(read RAX s) = 0` THEN ASM_REWRITE_TAC[] THENL
   [MESON_TAC[];ALL_TAC] THEN
  STRIP_TAC THEN EXISTS_TAC `tm:term` THEN
  MAP_EVERY EXISTS_TAC [`ks':int64 list`;`nodes':num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[WELLTYPED_LEMMA]);;
