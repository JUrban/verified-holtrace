(* The appendix has its own empty type and term tables. Negative wire
   distances still select the same objects when the entire proof's two
   tables are underneath them. Both parses have to succeed. *)
needs "../../proof/echo_gate.ml";;

let HT_RELATIVE_INDEX = prove
 (`!n xs m k i ys j zs.
    ht_relative (SUC n) xs /\ ht_read_index m xs = SOME(i,ys) /\
    ht_read_index k xs = SOME(j,zs)
    ==> i = j /\ ys = zs /\ i < m /\ ht_relative n ys`,
  REWRITE_TAC[ht_relative;HT_BIND;EXISTS_PAIR_THM;SND;option_INJ] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[ht_read_index;ht_short;ARITH;ht_adjust] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ]) THEN
  STRIP_TAC THEN FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (fun h -> rhs(concl h) = `ys:num list`)) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let ht_echo_indices =
  FIRST_X_ASSUM (fun h -> FIRST_ASSUM (fun i ->
    let m = rand(rator(lhs(concl i))) in
    if not(is_var(rand m)) then failwith "expected a local table" else
    FIRST_ASSUM (fun j ->
      if aconv (concl i) (concl j) then failwith "expected a second parse" else
      MP_TAC(MATCH_MP HT_RELATIVE_INDEX (CONJ h (CONJ i j)))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) STRIP_ASSUME_TAC));;

let HT_RELATIVE_PARAMETERS = prove
 (`!n xs ys args a b.
     ht_relative n args /\ ht_read_parameters xs n args = SOME a /\
     ht_read_parameters (APPEND xs ys) n args = SOME b ==> a = b`,
  INDUCT_TAC THEN REWRITE_TAC[ht_read_parameters;option_INJ] THENL [MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[HT_BIND;EXISTS_PAIR_THM;FST;SND;PAIR_EQ] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_echo_indices THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i -> FIRST_ASSUM (fun j -> FIRST_ASSUM (fun k ->
    MP_TAC(MATCH_MP h (CONJ i (CONJ j k))))))) THEN
  REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM (SUBST1_TAC o SYM o REWRITE_RULE[option_INJ] o
    check (fun th -> can (find_term (fun x -> x = `a:type list#num list` || x = `b:type list#num list`)) (concl th)
                       && is_eq(concl th)))) THEN
  ASM_SIMP_TAC[EL_APPEND]);;

let HT_ECHO_CONSTRUCTOR = prove
 (`!src ds name args a.
     ht_signature ds /\ ht_retains ds src /\
     ht_resolve_constructor (ht_operators src) name args = SOME a ==>
     ht_resolve_constructor (ht_operators ds) name args = SOME a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_RESOLVE_PROPER) THEN
  SUBGOAL_THEN `MEM (name,k,LENGTH(args:type list)) (ht_operators ds)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_retains;HT_OPERATORS_MEMBER]) THEN
    ASM_MESON_TAC[HT_OPERATORS_MEMBER];
    ASM_MESON_TAC[HT_TLU_RESOLVE]]);;

let ht_echo_unique =
  REPEAT(FIRST_ASSUM (fun i -> FIRST_ASSUM (fun j ->
    let th = REWRITE_RULE[option_INJ] (TRANS (SYM i) j) in
    if not(is_var(lhs(concl th))) || aconv (lhs(concl th)) (rhs(concl th))
    then failwith "no distinct values" else SUBST_ALL_TAC th)));;

let HT_LOCAL_TYPE = prove
 (`!src ds xs ys line a b.
     ht_signature ds /\ ht_retains ds src /\ ht_local_type line /\
     ht_full_type src xs line = SOME a /\
     ht_full_type ds (APPEND xs ys) line = SOME b ==> a = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_local_type;ht_full_type] THEN
  ASM_CASES_TAC `line:num list = []` THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  ASM_CASES_TAC `HD(line:num list) = 97` THEN ASM_REWRITE_TAC[] THENL [MESON_TAC[option_INJ];ALL_TAC] THEN
  ASM_CASES_TAC `HD(line:num list) = 98` THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[HT_BIND;option_INJ]) MP_TAC))) THEN
  ASM_REWRITE_TAC[ht_bind;HT_OPTION_GUARD;HT_BIND;option_INJ] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (fun h -> is_var(rhs(concl h)) && is_var(lhs(concl h))))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i -> FIRST_ASSUM (fun j ->
    SUBST_ALL_TAC (MATCH_MP HT_RELATIVE_PARAMETERS (CONJ h (CONJ i j)))))) THEN
  ht_echo_unique THEN
  REPEAT(FIRST_X_ASSUM (MP_TAC o check (is_cond o lhs o concl))) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[HT_ECHO_CONSTRUCTOR;option_INJ]);;

let HT_LOCAL_NODE = prove
 (`!xs ys tag args p q.
    ht_relative (SUC(SUC 0)) args /\
    ht_read_node xs tag args = SOME p /\ ht_read_node (APPEND xs ys) tag args = SOME q
    ==> p = q`,
  REWRITE_TAC[ht_read_node;ht_read_pair;HT_BIND;EXISTS_PAIR_THM;option_INJ;PAIR_EQ;
              FST;SND;UNWIND_THM1;UNWIND_THM2;HT_OPTION_GUARD] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_echo_indices THEN ht_echo_indices THEN
  REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (fun h -> is_var(rhs(concl h)) && is_var(lhs(concl h))))) THEN
  REPEAT(FIRST_X_ASSUM (MP_TAC o check (is_cond o lhs o concl))) THEN
  ASM_SIMP_TAC[EL_APPEND] THEN MESON_TAC[option_INJ]);;

let HT_LOCAL_FULL_NODE = prove
 (`!xs ys tag ty args p q.
    ht_relative (if tag = 101 \/ tag = 102 then SUC(SUC 0) else 0) args /\
    ht_full_node xs tag ty args = SOME p /\
    ht_full_node (APPEND xs ys) tag ty args = SOME q ==> p = q`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `tag = 100` THENL [ASM_REWRITE_TAC[ht_full_node] THEN MESON_TAC[option_INJ];ALL_TAC] THEN
  ASM_CASES_TAC `tag = 99` THENL
   [ASM_REWRITE_TAC[ht_full_node;ht_typed_node;ht_candidate] THEN MESON_TAC[option_INJ];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_full_node;ht_typed_node;ht_candidate;HT_BIND;HT_OPTION_GUARD;option_INJ] THEN
  COND_CASES_TAC THENL [MESON_TAC[HT_LOCAL_NODE];ASM_MESON_TAC[HT_NODE]]);;

let HT_LOCAL_TERM = prove
 (`!line tys us tms vs p q.
    ht_local_term line /\ ht_full_term tys tms line = SOME p /\
    ht_full_term (APPEND tys us) (APPEND tms vs) line = SOME q ==> p = q`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_full_term;option_DISTINCT;ht_local_term;HD;TL;
    HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;option_INJ;FST;SND;
    ARITH_RULE `(if b then 3 else 1) = SUC(if b then SUC(SUC 0) else 0)`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_echo_indices THEN
  REPEAT(FIRST_X_ASSUM (MP_TAC o check (fun h -> fst(strip_comb(lhs(concl h))) = `ht_full_node`))) THEN
  ASM_SIMP_TAC[EL_APPEND] THEN ASM_MESON_TAC[HT_LOCAL_FULL_NODE]);;
