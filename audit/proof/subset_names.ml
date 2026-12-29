(* The declaration manifest reserves a single namespace for constants
   introduced by both C and A. Its input order is chronological, with
   the abstraction followed by the representation on each A line. *)
needs "../../proof/manifest_fresh.ml";;
needs "../../proof/opindex.ml";;
needs "../../proof/ajoin_fact.ml";;
needs "../../proof/full_stream.ml";;

let ht_consumed = new_recursive_definition list_RECURSION
 `(ht_consumed [] = []:string list) /\
  (ht_consumed (CONS d ds) = APPEND (ht_consumed ds) (MAP FST (ht_schemes d)))`;;

let ht_names_ready = new_definition
 `ht_names_ready ds more <=>
    ht_mf_unique (APPEND (MAP ht_mf_key (ht_consumed ds)) more)`;;

let HT_NAMES_BEGIN = prove
 (`!pins. ht_mf_unique (MAP SND (MAP FST pins)) ==>
    ht_names_ready [] (MAP SND (MAP FST pins))`,
  REWRITE_TAC[ht_names_ready;ht_consumed;MAP;APPEND]);;

let HT_CONSUMED_SYMBOL = prove
 (`!ds n. MEM n (ht_consumed ds) <=> MEM n (MAP FST (ht_symbols ds))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_consumed;ht_symbols;MAP;MAP_APPEND;MEM_APPEND] THEN
  ASM_MESON_TAC[]);;

let HT_NAMES_NEXT = prove
 (`!ds n more. ht_names_ready ds (CONS (ht_mf_key n) more) ==> ht_symbol_fresh ds n`,
  REWRITE_TAC[ht_names_ready] THEN REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_MF_PREFIX) THEN
  REWRITE_TAC[ht_symbol_fresh;GSYM HT_CONSUMED_SYMBOL;ht_mf_valid;MEM_MAP] THEN
  MESON_TAC[HT_MF_PRIMITIVES]);;

let HT_NAMES_DEFINE = prove
 (`!ds n t more. ht_names_ready ds (CONS (ht_mf_key n) more) ==>
    ht_symbol_fresh ds n /\ ht_names_ready (CONS (HDefine n t) ds) more`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN ASSUME_TAC(MATCH_MP HT_NAMES_NEXT th)) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ht_names_ready ds (CONS (ht_mf_key n) more)` THEN
  REWRITE_TAC[ht_names_ready;ht_consumed;ht_schemes;MAP_APPEND;MAP;FST;GSYM APPEND_ASSOC;APPEND]);;

let HT_NAMES_SUBSET = prove
 (`!ds n k a r vs p more.
    ht_names_ready ds (CONS (ht_mf_key a) (CONS (ht_mf_key r) more)) ==>
    ht_symbol_fresh ds a /\ ht_symbol_fresh ds r /\ ~(a = r) /\
    ht_names_ready (CONS (HSubset n k a r vs p) ds) more`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    ASSUME_TAC th THEN MP_TAC(MATCH_MP HT_NAMES_NEXT (CONJUNCT2 (MATCH_MP
      (SPECL [`ds:ht_entry list`;`a:string`;`p:term`;`CONS (ht_mf_key r) more`] HT_NAMES_DEFINE) th))) THEN
    ASSUME_TAC (MATCH_MP HT_NAMES_NEXT th)) THEN
  REWRITE_TAC[ht_symbol_fresh;ht_symbols;ht_schemes;APPEND;MAP;FST;MEM] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_symbol_fresh;ht_names_ready]) THEN
  ASM_REWRITE_TAC[ht_names_ready;ht_consumed;ht_schemes;MAP_APPEND;MAP;FST;GSYM APPEND_ASSOC;APPEND] THEN
  MESON_TAC[]);;

let HT_NAMES_KEY = prove
 (`!bs name. ht_symbol (MAP val (bs:byte list)) = SOME name ==> bs = ht_mf_key name`,
  REWRITE_TAC[HT_SYMBOL;ht_mf_key] THEN MESON_TAC[HT_MF_BYTES]);;

let HT_AJ_RECORD = prove
 (`!policy ds tys tms db names req bs d h.
    ht_full_replaceable req /\ ht_theory policy (CONS d ds) /\
    ht_full_subset ds tys tms (LENGTH db) (MAP val (bs:byte list)) = SOME(d,h) /\
    ht_subset_test ds db h d ==>
    ht_full_record policy (CONS 65 (MAP val bs)) (ds,tys,tms,db,names,req) =
    SOME(CONS d ds,tys,tms,db,names,HIntroduce d (HD (ht_entry_facts d)))`,
  REWRITE_TAC[ht_theory] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_full_record;NOT_CONS_NIL;ht_kind;HD;TL;ht_bind;FST;SND;ht_full_install] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[ht_bind;FST;SND;ht_full_install]);;

let HT_AJ_INSTALL = prove
 (`!policy ds tys tms db names req bs u j ty p n a r vs op ab rb more.
    ht_theory policy ds /\ ht_full_replaceable req /\
    ht_aj_fact policy ds tys tms db bs u j ty p n a r vs /\
    ht_indexed ds /\ ~MEM n (MAP FST (ht_operators ds)) /\
    ht_symbol (MAP val (op:byte list)) = SOME n /\
    ~(ht_opnumber (LENGTH (ht_operators ds)) (MAP val op) = word 0) /\
    ht_names_ready ds (CONS ab (CONS rb more)) /\
    ht_symbol (MAP val ab) = SOME a /\ ht_symbol (MAP val rb) = SOME r ==>
    let k = ht_new_index ds n in
    let d = HSubset n k a r vs p in
    ht_opnumber (LENGTH (ht_operators ds)) (MAP val op) = word k /\
    ht_indexed (CONS d ds) /\ ht_names_ready (CONS d ds) more /\
    ht_theory policy (CONS d ds) /\
    ht_full_record policy (CONS 65 (MAP val bs)) (ds,tys,tms,db,names,req) =
    SOME(CONS d ds,tys,tms,db,names,HIntroduce d (HD (ht_entry_facts d)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ds:ht_entry list`;`op:byte list`;`n:string`] HT_OI_OPERATOR) THEN
  MP_TAC(SPECL [`ds:ht_entry list`;`n:string`;`ht_new_index ds n`;`a:string`;`r:string`;
                `vs:string list`;`p:term`;`more:(byte list)list`] HT_NAMES_SUBSET) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[HT_NAMES_KEY];STRIP_TAC] THEN
  ASM_SIMP_TAC[HT_INDEXED_SUBSET] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`policy:term->bool`;`ds:ht_entry list`;`tys:type list`;`tms:term list`;
            `db:(term list#term)list`;`bs:byte list`;`u:num`;`j:num`;`ty:type`;`p:term`;
            `n:string`;`a:string`;`r:string`;`vs:string list`] HT_AJ_EXTEND) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;ht_aj_fresh] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_AJ_RECORD THEN EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[]);;
