(* Compact term keys. Two 31-bit operand IDs and a two-bit constructor.
   Both variables and tagged defined constants live in the symbol space. *)
needs "../../proof/fast.ml";;
needs "../../proof/terms.ml";;

let ht_pack = new_definition
 `ht_pack tag a b:int64 = word(tag * 2 EXP 62 + a * 2 EXP 31 + b)`;;

let HT_PACK_VAL = prove
 (`!tag a b. tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31 ==>
     val(ht_pack tag a b) = tag * 2 EXP 62 + a * 2 EXP 31 + b`,
  REWRITE_TAC[ht_pack;VAL_WORD;DIMINDEX_64] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let HT_PACK_INJ = prove
 (`!tag a b tag' a' b'.
     tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\
     tag' < 4 /\ a' < 2 EXP 31 /\ b' < 2 EXP 31 /\
     ht_pack tag a b = ht_pack tag' a' b'
     ==> tag = tag' /\ a = a' /\ b = b'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `tag * 2 EXP 62 + a * 2 EXP 31 + b =
                tag' * 2 EXP 62 + a' * 2 EXP 31 + b'` MP_TAC THENL
   [ASM_MESON_TAC[HT_PACK_VAL];DISCH_TAC THEN ASM_CASES_TAC `tag:num = tag'` THEN ASM_CASES_TAC `a:num = a'` THEN ASM_ARITH_TAC]);;

let ht_codes = new_definition
 `ht_codes (R:num->A->bool) <=>
    (!i x y. R i x /\ R i y ==> x = y) /\
    (!i j x. R i x /\ R j x ==> i = j)`;;

let ht_shape = new_recursive_definition term_RECURSION
 `(ht_shape names types nodes (Var s ty) tag a b <=>
      tag = 0 /\ names a s /\ types b ty) /\
  (ht_shape names types nodes (Equal ty) tag a b <=>
      tag = 1 /\ a = 0 /\ types b ty) /\
  (ht_shape names types nodes (Select ty) tag a b <=>
      tag = 1 /\ a = 1 /\ types b ty) /\
  (ht_shape names types nodes (Comb f x) tag a b <=>
      tag = 2 /\ nodes a f /\ nodes b x) /\
  (ht_shape names types nodes (Abs s ty body) tag a b <=>
      tag = 3 /\ nodes a (Var s ty) /\ nodes b body)`;;


let HT_SHAPE_DECODE = prove
 (`!names types nodes t u tag a b.
    ht_codes names /\ ht_codes types /\ ht_codes nodes /\
    ht_shape names types nodes t tag a b /\ ht_shape names types nodes u tag a b ==>
    t = u`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `t:term` (cases "term")) THEN
  STRUCT_CASES_TAC (SPEC `u:term` (cases "term")) THEN
  REWRITE_TAC[ht_codes;ht_shape;term_INJ;term_DISTINCT] THEN
  REPEAT STRIP_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THEN
  ASM_MESON_TAC[term_INJ]);;

let HT_SHAPE_ENCODE = prove
 (`!names types nodes t tag a b tag' a' b'.
    ht_codes names /\ ht_codes types /\ ht_codes nodes /\
    ht_shape names types nodes t tag a b /\ ht_shape names types nodes t tag' a' b' ==>
    tag = tag' /\ a = a' /\ b = b'`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `t:term` (cases "term")) THEN
  REWRITE_TAC[ht_codes;ht_shape] THEN MESON_TAC[]);;

let ht_key = new_definition
 `ht_key names types nodes k t <=>
    ht_wt t /\ ?tag a b. tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\
               ht_shape names types nodes t tag a b /\ k = ht_pack tag a b`;;

let HT_KEY_DECODE = prove
 (`!names types nodes k t u.
    ht_codes names /\ ht_codes types /\ ht_codes nodes /\
    ht_key names types nodes k t /\ ht_key names types nodes k u ==> t = u`,
  REWRITE_TAC[ht_key] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tag:num = tag' /\ a:num = a' /\ b:num = b'` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_PACK_INJ THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[HT_SHAPE_DECODE]]);;

let HT_KEY_ENCODE = prove
 (`!names types nodes k l t.
    ht_codes names /\ ht_codes types /\ ht_codes nodes /\
    ht_key names types nodes k t /\ ht_key names types nodes l t ==> k = l`,
  REWRITE_TAC[ht_key] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tag:num = tag' /\ a:num = a' /\ b:num = b'` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_SHAPE_ENCODE];ASM_REWRITE_TAC[]]);;


let HT_KEY_EXTEND = prove
 (`!names types nodes k t names' types' nodes'.
   ht_key names types nodes k t /\
   (!i x. names i x ==> names' i x) /\
   (!i x. types i x ==> types' i x) /\
   (!i x. nodes i x ==> nodes' i x) ==>
   ht_key names' types' nodes' k t`,
  REWRITE_TAC[ht_key] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`tag:num`;`a:num`;`b:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC (SPEC `t:term` (cases "term")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_shape]) THEN
  REWRITE_TAC[ht_shape] THEN ASM_MESON_TAC[]);;

let ht_dag = new_definition
 `ht_dag names types nodes ks <=>
    ht_codes names /\ ht_codes types /\ ht_codes nodes /\ ht_canonical ks /\
    (!i k. MEM (i,k) (ht_records ks) ==>
           ?t. nodes (SUC i) t /\ ht_key names types nodes k t) /\
    (!id t. nodes id t ==>
           ?i k. id = SUC i /\ MEM (i,k) (ht_records ks) /\
                 ht_key names types nodes k t)`;;

let HT_DAG_EMPTY = prove
 (`!names types. ht_codes names /\ ht_codes types ==>
     ht_dag names types (\i t. F) []`,
  REWRITE_TAC[ht_dag;ht_codes;HT_CANONICAL;ht_records;MEM] THEN MESON_TAC[]);;

let HT_DAG_EQUALITY = prove
 (`!names types nodes ks i j x y.
    ht_dag names types nodes ks /\ nodes i x /\ nodes j y ==> (i = j <=> x = y)`,
  REWRITE_TAC[ht_dag;ht_codes] THEN MESON_TAC[]);;

let HT_DAG_WT = prove
 (`!names types nodes ks i t. ht_dag names types nodes ks /\ nodes i t ==> welltyped t`,
  REWRITE_TAC[ht_dag;ht_key;HT_WT] THEN MESON_TAC[]);;


let HT_DAG_KEY = prove
 (`!names types nodes ks k t i.
    ht_dag names types nodes ks /\ ht_key names types nodes k t ==>
    (nodes i t <=> ?j. i = SUC j /\ MEM (j,k) (ht_records ks))`,
  REWRITE_TAC[ht_dag] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPECL [`i:num`;`t:term`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[HT_KEY_ENCODE];
    STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o SPECL [`j:num`;`k:int64`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[HT_KEY_DECODE]]);;

let ht_add_term = new_definition
 `ht_add_term (nodes:num->term->bool) id t = \i x. nodes i x \/ (i = id /\ x = t)`;;

let HT_ADD_CODES = prove
 (`!names types nodes ks k t.
    ht_dag names types nodes ks /\ ht_key names types nodes k t /\ ~MEM k ks ==>
    ht_codes (ht_add_term nodes (SUC (LENGTH ks)) t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. ~nodes (SUC (LENGTH (ks:int64 list))) (x:term)` ASSUME_TAC THENL
   [UNDISCH_TAC `ht_dag names types nodes ks` THEN REWRITE_TAC[ht_dag] THEN
    MESON_TAC[HT_RECORD_BOUND;LT_REFL;SUC_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. ~nodes i (t:term)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_DAG_KEY;HT_RECORD_KEY];ALL_TAC] THEN
  SUBGOAL_THEN `ht_codes (nodes:num->term->bool)` MP_TAC THENL
   [ASM_MESON_TAC[ht_dag];ALL_TAC] THEN
  REWRITE_TAC[ht_codes;ht_add_term] THEN ASM_MESON_TAC[]);;


let HT_KEY_ADD = prove
 (`!names types nodes k t id u. ht_key names types nodes k t ==>
    ht_key names types (ht_add_term nodes id u) k t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_KEY_EXTEND THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;
                        `nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[ht_add_term] THEN MESON_TAC[]);;

let HT_DAG_CONS = prove
 (`!names types nodes ks k t.
    ht_dag names types nodes ks /\ ht_key names types nodes k t /\ ~MEM k ks ==>
    ht_dag names types (ht_add_term nodes (SUC (LENGTH ks)) t) (CONS k ks)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    ASSUME_TAC (MATCH_MP HT_ADD_CODES th) THEN
    STRIP_ASSUME_TAC (REWRITE_RULE[ht_dag] th)) THEN
  REWRITE_TAC[ht_dag;HT_CANONICAL;ht_records;MEM;PAIR_EQ] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `t:term` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[ht_add_term];MATCH_MP_TAC HT_KEY_ADD THEN ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM (MP_TAC o SPECL [`i:num`;`k':int64`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `t':term` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[ht_add_term];MATCH_MP_TAC HT_KEY_ADD THEN ASM_REWRITE_TAC[]]];
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV) [ht_add_term] THEN
    BETA_TAC THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [FIRST_X_ASSUM (MP_TAC o SPECL [`id:num`;`t':term`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`i:num`;`k':int64`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HT_KEY_ADD THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`LENGTH (ks:int64 list)`;`k:int64`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_KEY_ADD THEN ASM_REWRITE_TAC[]]]);;


let HT_DAG_INTERN = prove
 (`!names types nodes ks hash cap k t ks' id.
    ht_dag names types nodes ks /\ ht_key names types nodes k t /\
    ht_intern hash cap ks k = SOME(ks',id) ==>
    ?nodes'. ht_dag names types nodes' ks' /\ nodes' id t /\
             (!i x. nodes i x ==> nodes' i x)`,
  REWRITE_TAC[ht_intern;LET_DEF;LET_END_DEF;HT_ID_MISS] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[HT_OPTION_GUARD;option_INJ;PAIR_EQ] THEN STRIP_TAC THENL
   [EXISTS_TAC `ht_add_term nodes (SUC (LENGTH (ks:int64 list))) (t:term)` THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[HT_DAG_CONS];
      REWRITE_TAC[ht_add_term] THEN ASM_MESON_TAC[]];
    EXISTS_TAC `nodes:num->term->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[HT_DAG_KEY;ht_dag;HT_ID_EXACT;HT_RECORD_KEY]]);;

let HT_DAG_INTERN_POST = prove
 (`!names types nodes ks hash cap k t base tbl bins s.
    ht_dag names types nodes ks /\ ht_key names types nodes k t /\
    LENGTH ks <= cap /\ cap < 2 EXP 31 /\
    ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s ==>
    (if val(read RAX s) = 0 then
       ~MEM k ks /\ LENGTH ks = cap /\ ht_dictionary hash cap base tbl bins ks s
     else
       ?ks' nodes'. ht_dictionary hash cap base tbl bins ks' s /\
             ht_dag names types nodes' ks' /\ nodes' (val(read RAX s)) t /\
             LENGTH ks' = (if MEM k ks then LENGTH ks else SUC(LENGTH ks)) /\
             (!i x. nodes i x ==> nodes' i x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_canonical ks` ASSUME_TAC THENL [ASM_MESON_TAC[ht_dag];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MP_TAC(SPECL [`hash:int64->num`;`cap:num`;`ks:int64 list`;`k:int64`;
                  `base:int64`;`tbl:int64`;`bins:num`;`s:x86state`] HT_INTERN_POST) THEN
    ASM_REWRITE_TAC[ht_intern_contract] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?ks' id. ht_intern hash cap ks k = SOME(ks',id)`
    (X_CHOOSE_THEN `ks':int64 list` (X_CHOOSE_THEN `id:num` ASSUME_TAC)) THENL
   [UNDISCH_TAC `ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s` THEN
    SPEC_TAC(`ht_intern hash cap ks k`,`p:(int64 list#num)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;ht_intern_result] THEN
    ASM_MESON_TAC[VAL_WORD_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;
      `nodes:num->term->bool`;`ks:int64 list`;`hash:int64->num`;`cap:num`;
      `k:int64`;`t:term`;`ks':int64 list`;`id:num`] HT_DAG_INTERN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_THEN `nodes':num->term->bool`
    STRIP_ASSUME_TAC) THEN MAP_EVERY EXISTS_TAC [`ks':int64 list`;`nodes':num->term->bool`] THEN
  MP_TAC(SPECL [`hash:int64->num`;`cap:num`;`ks:int64 list`;`k:int64`;
                `ks':int64 list`;`id:num`] HT_INTERN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `id < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP HT_RECORD_BOUND) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `val(read RAX s) = id` SUBST1_TAC THENL
   [SUBGOAL_THEN `read RAX s = word id` SUBST1_TAC THENL
     [UNDISCH_TAC `ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s` THEN
      ASM_REWRITE_TAC[ht_intern_result] THEN MESON_TAC[];
      REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC];
    UNDISCH_TAC `ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s` THEN
    ASM_REWRITE_TAC[ht_intern_result;ht_dictionary] THEN ASM_MESON_TAC[HT_INTERN_LENGTH]]);;

let HT_FAST_DAG = prove
 (`!names types nodes t hash ks k base cap tbl bins pc stack ra.
    ht_dag names types nodes ks /\ ht_key names types nodes k t /\
    cap < 2 EXP 31 /\ hash k < bins /\ bins <= 2 EXP 61 /\
    nonoverlapping (base,16*cap) (tbl,8*bins) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_fast_mc);(stack,8)]
                              [(base,16*cap);(tbl,8*bins)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_fast_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;k;word_add tbl (word(8*hash k))] s /\
           ht_dictionary hash cap base tbl bins ks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (if val(read RAX s) = 0 then
       ~MEM k ks /\ LENGTH ks = cap /\ ht_dictionary hash cap base tbl bins ks s
     else
       ?ks' nodes'. ht_dictionary hash cap base tbl bins ks' s /\
             ht_dag names types nodes' ks' /\ nodes' (val(read RAX s)) t /\
             LENGTH ks' = (if MEM k ks then LENGTH ks else SUC(LENGTH ks)) /\
             (!i x. nodes i x ==> nodes' i x)))
      (MAYCHANGE [RIP;RSP;RAX;RDX;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*hash k)))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ht_dictionary] THEN REPEAT STRIP_TAC THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_intern_result hash ks base tbl bins (ht_intern hash cap ks k) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC (REWRITE_RULE[ht_dictionary] HT_DAG_INTERN_POST) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_FAST_SUBROUTINE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
