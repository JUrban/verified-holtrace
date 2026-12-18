(* The passed name rows form one chronological stream. A consumes two,
   C consumes one. The symbol index contains only C equations. *)
needs "../../proof/typed_agree.ml";;

let ht_td_names = new_definition
 `ht_td_names (pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list) =
    MAP SND (MAP FST pins)`;;

let ht_td_empty_row = new_definition
 `ht_td_empty_row ((p:int64,bs:byte list),(u:int64,xs:int16 list),(v:int64,ys:int16 list)) <=>
    xs = [] /\ ys = []`;;

let ht_td_manifest = new_definition
 `ht_td_manifest root pins ds pin rest <=>
    ht_names_ready ds (ht_td_names rest) /\
    ?pre. pins = APPEND pre rest /\ pin = ht_pin_at root (LENGTH pre) /\
          ht_td_names pre = MAP ht_mf_key (ht_consumed ds)`;;

let HT_TD_MANIFEST_START = prove
 (`!root pins. ht_names_ready [] (MAP SND (MAP FST pins)) ==>
    ht_td_manifest root pins [] root pins`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_manifest;ht_td_names;ht_consumed;MAP] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `[]:((int64#byte list)#(int64#int16 list)#int64#int16 list)list` THEN
  REWRITE_TAC[APPEND;LENGTH;ht_pin_at;MULT_CLAUSES;WORD_ADD_0;MAP]);;

let HT_TD_MANIFEST_C = prove
 (`!root pins ds pin f rest n t.
    ht_td_manifest root pins ds pin (CONS f rest) /\ SND(FST f) = ht_mf_key n ==>
    ht_symbol_fresh ds n /\
    ht_td_manifest root pins (CONS (HDefine n t) ds) (word_add pin (word 48)) rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_manifest;ht_td_names;MAP] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP
    (ISPECL [`ds:ht_entry list`;`n:string`;`t:term`] HT_NAMES_DEFINE) o
    REWRITE_RULE[ASSUME `SND(FST (f:(int64#byte list)#(int64#int16 list)#int64#int16 list)) =
                         ht_mf_key n`]) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `APPEND pre [f:(int64#byte list)#(int64#int16 list)#int64#int16 list]` THEN
  ASM_REWRITE_TAC[ht_consumed;ht_schemes;MAP_APPEND;MAP;FST;GSYM APPEND_ASSOC;APPEND;
    LENGTH_APPEND;LENGTH;ht_pin_at;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
    ARITH_RULE `48*(i+SUC 0) = 48*i+48`]);;

let HT_TD_MANIFEST_A = prove
 (`!root pins ds pin f g rest n k a r vs pred.
    ht_td_manifest root pins ds pin (CONS f (CONS g rest)) /\
    SND(FST f) = ht_mf_key a /\ SND(FST g) = ht_mf_key r /\
    ht_names_ready (CONS (HSubset n k a r vs pred) ds) (ht_td_names rest) ==>
    ht_td_manifest root pins (CONS (HSubset n k a r vs pred) ds) (word_add pin (word 96)) rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_manifest;ht_td_names] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `APPEND pre [f;g] : ((int64#byte list)#(int64#int16 list)#int64#int16 list)list` THEN
  ASM_REWRITE_TAC[ht_consumed;ht_schemes;MAP_APPEND;MAP;FST;GSYM APPEND_ASSOC;APPEND;
    LENGTH_APPEND;LENGTH;ht_pin_at;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
    ARITH_RULE `48*(i+SUC(SUC 0)) = 48*i+96`]);;

let ht_td_const = new_recursive_definition ht_entry_RECURSION
 `(ht_td_const (HDefine n t) = [(n,t)]) /\
  (ht_td_const (HSubset n k a r vs p) = []:(string#term)list)`;;

let ht_td_env = new_recursive_definition list_RECURSION
 `(ht_td_env [] = []:(string#term)list) /\
  (ht_td_env (CONS d ds) = APPEND (ht_td_const d) (ht_td_env ds))`;;

let ht_td_last = new_definition
 `ht_td_last ds req <=>
    !n t p. req = HIntroduce (HDefine n t) p ==>
      p = ht_defeq n t /\ ?before. ds = CONS (HDefine n t) before`;;

let HT_TD_ENV_MEMBER = prove
 (`!ds n t. MEM (n,t) (ht_td_env ds) <=> MEM (HDefine n t) ds`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_td_env;MEM] THEN
  STRUCT_CASES_TAC (SPEC `h:ht_entry` (cases "ht_entry")) THEN
  ASM_REWRITE_TAC[ht_td_const;APPEND;MEM;PAIR_EQ;injectivity "ht_entry";distinctness "ht_entry"]);;

let HT_TD_LAST_DEFINE = prove
 (`!ds n t. ht_td_last (CONS (HDefine n t) ds) (HIntroduce (HDefine n t) (ht_defeq n t))`,
  REWRITE_TAC[ht_td_last;injectivity "ht_request";injectivity "ht_entry"] THEN MESON_TAC[]);;

let HT_TD_LAST_SUBSET = prove
 (`!ctx ds req s. ht_dr_pending ctx ds req s ==> ht_td_last ds req`,
  REWRITE_TAC[ht_dr_pending;ht_td_last;ht_dr_request] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_DR_MEMBER) THEN
  ASM_REWRITE_TAC[injectivity "ht_request"] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ht_subset_entry d` THEN ASM_REWRITE_TAC[ht_subset_entry]);;

let HT_TD_PIN_COUNT = prove
 (`!root pins ds pin rest.
    ht_td_manifest root pins ds pin rest /\ LENGTH pins < 2 EXP 64 /\
    ALL ht_pin_bounds pins /\ ALL ht_td_empty_row pins ==>
    LENGTH rest < 2 EXP 64 /\ ALL ht_pin_bounds rest /\ ALL ht_td_empty_row rest`,
  REWRITE_TAC[ht_td_manifest] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun h -> if is_eq(concl h) && is_var(lhs(concl h)) &&
    fst(dest_var(lhs(concl h))) = "pins" then SUBST_ALL_TAC h else failwith "pins") THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ALL_APPEND;LENGTH_APPEND]) THEN ASM_MESON_TAC[ARITH_RULE
    `a + b < n ==> b < n`]);;
