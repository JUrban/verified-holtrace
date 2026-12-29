(* An operator number alone need not identify the same type name
   in two files. For every extra subset declaration, find the probe
   in the checked appendix and use uniqueness in the proof signature
   to recover the name that the comparison vector omits. *)
needs "../../proof/echo_prefix.ml";;
needs "../../proof/echo_probe.ml";;

let HT_PROBE_PARAMETERS = prove
 (`!k xs ts n args rest.
     ht_probe_tail k xs = SOME n /\ ht_read_parameters ts k xs = SOME(args,rest)
     ==> ht_symbol rest = SOME n`,
  INDUCT_TAC THEN REWRITE_TAC[ht_probe_tail;ht_read_parameters;option_INJ;PAIR_EQ] THENL
   [MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[DE_MORGAN_THM;NOT_CLAUSES]) THEN
  ASM_REWRITE_TAC[HT_BIND;EXISTS_PAIR_THM;FST;SND;ht_read_index;ht_short;ARITH] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT;HT_ADJUST_NEG;option_INJ;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p2:num list = p2'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[option_INJ;PAIR_EQ];ASM_MESON_TAC[]]);;

let HT_PROBE_TYPE = prove
 (`!line n ds ts ty.
     ht_probe_head line n /\ ~(n = "bool") /\ ~(n = "fun") /\
     ht_full_type ds ts line = SOME ty ==>
     ?k args. MEM (n,k,LENGTH args) (ht_operators ds) /\ ty = ht_tyapp k args`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_probe_head] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE LAND_CONV [ht_full_type]) THEN
  ASM_REWRITE_TAC[ARITH;HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;FST;SND] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HT_BIND;EXISTS_PAIR_THM;FST;SND]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check(is_exists o concl)) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun h -> FIRST_ASSUM(fun i ->
    let th=REWRITE_RULE[option_INJ;PAIR_EQ] (TRANS (SYM h) i) in
    if not(is_conj(concl th)) then failwith "pair" else
    CONJUNCTS_THEN SUBST_ALL_TAC th)) THEN
  FIRST_ASSUM(fun h -> FIRST_ASSUM(fun i -> ASSUME_TAC (MATCH_MP HT_PROBE_PARAMETERS (CONJ h i)))) THEN
  ht_echo_unique THEN FIRST_X_ASSUM(MP_TAC o check(is_cond o lhs o concl)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[HT_RESOLVE_PROPER]);;

(* b2-1-2 fun builds a function whose domain is the preceding
   type. c-1 followed by the representation name cites a constant
   at exactly that function type. *)
let ht_probe_parse =
 [ht_read_mag;ht_digit;ht_value;ht_scan;ht_skip;ht_read_index;ht_short;ht_adjust;
  LET_DEF;LET_END_DEF;NOT_CONS_NIL;LENGTH;HD;TL;ht_bind;FST;SND;ARITH];;

let HT_PROBE_FUN = prove
 (`!ds a ts ty.
     ht_full_type ds (CONS a ts) [98;50;45;49;45;50;32;102;117;110] = SOME ty ==>
     ?b. ty = Fun a b`,
  let symbol = prove (`ht_symbol [102;117;110] = SOME "fun"`,
    REWRITE_TAC[HT_SYMBOL;ht_text;ht_ascii;NOT_CONS_NIL;MAP;ARITH]) in
  let steps = CONJUNCT2 ht_read_parameters in
  let param t = REWRITE_RULE[ARITH] (INST [t,`n:num`] steps) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_full_type] THEN
  REWRITE_TAC(ht_probe_parse @ [param `1`;param `0`;ht_read_parameters;symbol;
     CONS_11;NOT_CONS_NIL;option_INJ;option_DISTINCT]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC(ht_probe_parse @
    [param `1`;param `0`;ht_read_parameters;symbol;CONS_11;NOT_CONS_NIL;EL;
     option_INJ;option_DISTINCT])) THEN MESON_TAC[]);;

let HT_PROBE_CONST = prove
 (`!ty ts ms r t.
     ~(r = "") /\ ~(r = "=") /\ ~(r = "@") /\
     ht_full_term (CONS ty ts) ms (APPEND [99;45;49;32] (ht_text r)) = SOME t
     ==> t = Var (ht_const r) ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_symbol (ht_text r) = SOME r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HT_SYMBOL];ALL_TAC] THEN
  SUBGOAL_THEN `~(ht_text r = [61]) /\ ~(ht_text r = [64])` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ht_symbol [61] = SOME "=" /\ ht_symbol [64] = SOME "@"` MP_TAC THENL
     [REWRITE_TAC[HT_SYMBOL;ht_text;ht_ascii;NOT_CONS_NIL;MAP;ARITH];
      ASM_MESON_TAC[option_INJ]];ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o check(fun h -> fst(strip_comb(lhs(concl h))) = `ht_full_term`)) THEN
  ASM_REWRITE_TAC(ht_probe_parse @ [APPEND;ht_full_term;ht_full_node;typeof;EL;
     option_INJ;option_DISTINCT]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC(ht_probe_parse @
    [ht_full_node;typeof;EL;option_INJ;option_DISTINCT])) THEN MESON_TAC[]);;

let HT_PROBE_SPLIT = prove
 (`!lines n r. ht_probe lines n r ==>
     ?before line after. ht_probe_head line n /\
       lines = APPEND before (APPEND
        [line;[98;50;45;49;45;50;32;102;117;110];APPEND [99;45;49;32] (ht_text r)] after)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_probe] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC MP_TAC) THENL
   [MAP_EVERY EXISTS_TAC [`[]:(num list)list`;`h:num list`;`TL(TL(t:(num list)list))`] THEN
    ASM_REWRITE_TAC[APPEND;CONS_11] THEN
    GEN_REWRITE_TAC LAND_CONV [MATCH_MP (ISPEC `t:(num list)list` CONS_HD_TL)
       (ASSUME `~(t:(num list)list = [])`)] THEN
    ASM_REWRITE_TAC[CONS_11] THEN
    MP_TAC(ISPEC `TL(t:(num list)list)` CONS_HD_TL) THEN ASM_REWRITE_TAC[APPEND];
    DISCH_TAC THEN FIRST_X_ASSUM (fun h -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP h)) THEN
    MAP_EVERY EXISTS_TAC [`CONS (h:num list) before`;`line:num list`;`after:(num list)list`] THEN
    ASM_REWRITE_TAC[APPEND]]);;

let HT_PROBE_STEPS = prove
 (`!policy line ds ts ms db names req u n r.
    ht_probe_head line n /\
    ~(n = "bool") /\ ~(n = "fun") /\ ~(r = "") /\ ~(r = "=") /\ ~(r = "@") /\
    ht_echo_run policy [line;[98;50;45;49;45;50;32;102;117;110];APPEND [99;45;49;32] (ht_text r)]
      (ds,ts,ms,db,names,req) = SOME u ==>
    ?k args b. MEM (n,k,LENGTH args) (ht_operators ds) /\
               ht_symbol_instance ds r (Fun (ht_tyapp k args) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_probe_head]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [ht_echo_run]) THEN
  ASM_REWRITE_TAC[ht_full_record;ht_kind;HT_BIND;HT_OPTION_GUARD;ht_echo_run;
     NOT_CONS_NIL;HD;ARITH;APPEND;option_INJ] THEN
  STRIP_TAC THEN
  REPLICATE_TAC 2
   (FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check(is_pair o lhs o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o check(is_exists o concl) o
      REWRITE_RULE[ht_full_record;ht_kind;HT_BIND;HT_OPTION_GUARD;NOT_CONS_NIL;
        HD;ARITH;option_INJ] o check (fun h -> fst(strip_comb(lhs(concl h))) = `ht_full_record`)) THEN
    STRIP_TAC) THEN
  MP_TAC(SPECL [`line:num list`;`n:string`;`ds:ht_entry list`;`ts:type list`;`x':type`] HT_PROBE_TYPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_PROBE_FUN) THEN
  MP_TAC (SPECL [`x:type`;`CONS (x':type) ts`;`ms:term list`;`r:string`;`x'':term`]
     (REWRITE_RULE[APPEND] HT_PROBE_CONST)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`k:num`;`args:type list`;`b:type`] THEN
  UNDISCH_TAC `ht_in_language ds x''` THEN
  ASM_REWRITE_TAC[ht_in_language;ht_const;ht_user;CONS_11;HD] THEN
  CONV_TAC (DEPTH_CONV CHAR_EQ_CONV) THEN MESON_TAC[]);;

let HT_PROBE_SCAN = prove
 (`!lines policy st ds hp n r.
    ALL ht_echo_syntax lines /\ ht_full_fold policy lines st = SOME(ds,hp) /\
    ~(n = "bool") /\ ~(n = "fun") /\ ~(r = "") /\ ~(r = "=") /\ ~(r = "@") /\
    ht_probe lines n r ==>
    ?k args b. MEM (n,k,LENGTH args) (ht_operators ds) /\
               ht_symbol_instance ds r (Fun (ht_tyapp k args) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_PROBE_SPLIT) THEN
  FIRST_X_ASSUM (SUBST_ALL_TAC o check(fun h -> lhs(concl h) = `lines:(num list)list`)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HT_ECHO_CUT) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (ASSUME_TAC o GEN_REWRITE_RULE I [ALL_APPEND]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check(is_conj o concl))) THEN
  FIRST_ASSUM(fun h -> FIRST_ASSUM(fun i ->
    SUBST1_TAC(REWRITE_RULE[FST] (MATCH_MP HT_ECHO_STATIC (CONJ h i))))) THEN
  FIRST_ASSUM (fun h ->
    if not(is_pair(rand(lhs(concl h)))) then failwith "tail" else
    STRIP_ASSUME_TAC(MATCH_MP HT_ECHO_CUT h)) THEN
  FIRST_ASSUM(fun h ->
    let t = lhs(concl h) in
    if fst(strip_comb t) <> `ht_echo_run` || not(is_pair(rand t)) then failwith "run" else
    let rec fields p = if is_pair p then lhand p :: fields(rand p) else [p] in
    MP_TAC (SPECL([`policy:term->bool`;`line:num list`] @ fields(rand t) @
                   [rand(rhs(concl h));`n:string`;`r:string`]) HT_PROBE_STEPS)) THEN
  ASM_REWRITE_TAC[]);;

(* A representation constant has a unique owner and type scheme.
   Every instance of its domain preserves the type operator. *)
let HT_PROBE_DISTINCT = prove
 (`!ds n k a r vs p. ht_signature ds /\ MEM (HSubset n k a r vs p) ds ==> ~(a = r)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;ht_signature] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check(is_var o rhs o concl)) THEN
    FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_can_declare]) THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;

let HT_PROBE_REP = prove
 (`!ds n k a r vs p j args b.
     ht_signature ds /\ MEM (HSubset n k a r vs p) ds /\
     ht_symbol_instance ds r (Fun (ht_tyapp j args) b) ==> k = j`,
  REWRITE_TAC[ht_symbol_instance;GSYM EX_MEM;EXISTS_PAIR_THM;FST;SND;HT_SYMBOLS_MEMBER] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `d = HSubset n k a r vs p` SUBST_ALL_TAC THENL
   [FIRST_ASSUM(fun h -> MATCH_MP_TAC(MATCH_MP HT_SYMBOL_OWNER h)) THEN
    MAP_EVERY EXISTS_TAC [`r:string`;`p2:type`;`Fun (ht_tyapp k (MAP Tyvar vs)) (domain (typeof p))`] THEN
    ASM_REWRITE_TAC[ht_schemes;MEM] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE RAND_CONV [ht_schemes]) THEN
    REWRITE_TAC[MEM;PAIR_EQ] THEN
    SUBGOAL_THEN `~(a:string = r)` ASSUME_TAC THENL [ASM_MESON_TAC[HT_PROBE_DISTINCT];ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ht_instance_of]) THEN
    ASM_REWRITE_TAC[TYPE_SUBST;HT_TYAPP_SUBST;type_INJ;HT_TYAPP_INJ] THEN
    STRIP_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[TYPE_SUBST;HT_TYAPP_SUBST;type_INJ;HT_TYAPP_INJ]]);;

let HT_PROBE_NAME = prove
 (`!ds n k a r vs p m j args b.
     ht_signature ds /\ MEM (HSubset n k a r vs p) ds /\ ~(m = "ind") /\
     MEM (m,j,LENGTH args) (ht_operators ds) /\
     ht_symbol_instance ds r (Fun (ht_tyapp j args) b) ==> n = m`,
  REWRITE_TAC[HT_OPERATORS_MEMBER;PAIR_EQ] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `k:num = j` ASSUME_TAC THENL [ASM_MESON_TAC[HT_PROBE_REP];ALL_TAC] THEN
  SUBGOAL_THEN `d = HSubset n k a r vs p` SUBST_ALL_TAC THENL
   [FIRST_ASSUM(fun h -> MATCH_MP_TAC(MATCH_MP HT_TYPE_OWNER h)) THEN
    MAP_EVERY EXISTS_TAC [`m:string`;`j:num`;`LENGTH(args:type list)`;
                          `n:string`;`k:num`;`LENGTH(vs:string list)`] THEN
    ASM_REWRITE_TAC[ht_tyops;MEM];
    FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE RAND_CONV [ht_tyops]) THEN
    REWRITE_TAC[MEM;PAIR_EQ] THEN MESON_TAC[]]);;

let HT_PROBE_IDENTIFIES = prove
 (`!lines policy st ds hp d e.
     ht_signature ds /\ ALL ht_echo_syntax lines /\
     ht_full_fold policy lines st = SOME(ds,hp) /\
     MEM d ds /\ ht_probe_entry lines e /\ ht_anchor_words d = ht_anchor_words e ==>
     d = e`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `d:ht_entry` (cases "ht_entry")) THEN
  STRUCT_CASES_TAC (SPEC `e:ht_entry` (cases "ht_entry")) THEN
  REWRITE_TAC[ht_probe_entry;ht_anchor_words;HT_EXPECT_INJ;ht_anchor_fact;ht_user;ht_defeq;
    ht_bijections;LET_DEF;LET_END_DEF;SND;equation;term_DISTINCT;term_INJ;
    ht_const;CONS_11;type_INJ;HT_TYAPP_INJ;HT_ANCHOR_VARS;injectivity "ht_entry"] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[HT_PROBE_SCAN;HT_PROBE_NAME]);;

(* Both the original and the combined front ends imply this guard. *)
let HT_PROBE_LEGACY = prove
 (`!src g plan ys. ht_scale_guard src [] g plan ==> ht_probe_guard ys src g plan`,
  REWRITE_TAC[ht_scale_guard;ht_probe_guard;ALL;GSYM ALL_MEM] THEN MESON_TAC[]);;

let HT_PROBE_DATA = prove
 (`!src qs g plan. ht_probe_guard qs src g plan ==>
    let job = ht_task_make(g,ht_flt_axioms,plan) in
    ht_task_goal job = g /\ ht_task_axioms job = ht_flt_axioms /\
    ht_task_plan job = plan /\ ht_task_policy job = ht_flt_policy`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_probe_guard;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_task_valid(g,ht_flt_axioms,plan)`
   (STRIP_ASSUME_TAC o MATCH_MP HT_TASK_DATA) THENL
   [ASM_REWRITE_TAC[ht_task_valid] THEN CONJ_TAC THENL
     [REWRITE_TAC[ht_flt_axioms;LENGTH;ARITH];
      MP_TAC HT_FLT_AXIOMS THEN REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]];
    ASM_REWRITE_TAC[FUN_EQ_THM;ht_task_policy;ht_flt_policy]]);;

let ht_probe_anchors = new_definition
 `ht_probe_anchors ds plan <=>
     !e. MEM e plan ==> ?d. MEM d ds /\ ht_anchor_words d = ht_anchor_words e /\
                             (ht_anchor_named e ==> d = e)`;;

let HT_PROBE_CHECK = prove
 (`!ys src g plan ds bs. ht_probe_guard ys src g plan /\
      ht_task_check (ht_task_make(g,ht_flt_axioms,plan)) bs = SOME ds ==>
      ht_full_check ht_flt_policy bs = SOME(ds,[],g) /\ ht_probe_anchors ds plan`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o
    REWRITE_RULE[LET_DEF;LET_END_DEF] o MATCH_MP HT_PROBE_DATA)
    (MP_TAC o MATCH_MP HT_TASK_ACCEPT)) THEN
  ASM_REWRITE_TAC[ht_probe_anchors;ht_task_anchors;MEM]);;

let HT_PROBE_INCLUSION = prove
 (`!ys src g plan ds lines policy st hp.
    ht_probe_guard ys src g plan /\ ht_probe_anchors ds plan /\ ht_signature ds /\
    ALL ht_echo_syntax ys /\ ht_full_fold policy (APPEND lines ys) st = SOME(ds,hp)
    ==> ht_retains ds plan /\ ht_retains ds src`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_probe_guard;ht_probe_anchors;GSYM ALL_MEM] THEN
  STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_ECHO_CUT) THEN
  SUBGOAL_THEN `!d e. MEM d ds /\ ht_probe_entry ys e /\
                       ht_anchor_words d = ht_anchor_words e ==> d = e` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_PROBE_IDENTIFIES THEN
    MAP_EVERY EXISTS_TAC [`ys:(num list)list`;`policy:term->bool`;
      `u:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`;
      `ds:ht_entry list`;`hp:term list#term`] THEN ASM_REWRITE_TAC[GSYM ALL_MEM];
    REWRITE_TAC[ht_retains] THEN ASM_MESON_TAC[]]);;
