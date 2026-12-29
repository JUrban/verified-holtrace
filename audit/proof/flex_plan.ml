(* A row with NONE has a checked name and two empty word vectors.
   It consumes one declaration, whose actual body enters the history.
   SOME specifies the exact introduction and claim independently. *)
needs "../../proof/manifest_fresh.ml";;

let ht_fp_format = new_recursive_definition option_RECURSION
 `(ht_fp_format NONE name = (ht_text name,[],[])) /\
  (ht_fp_format (SOME rhs) name = ht_declaration_pin (name,rhs))`;;

let ht_fp_row = new_definition
 `ht_fp_row d = ht_fp_format (SND d) (FST d)`;;

let ht_fp_closed = new_definition
 `ht_fp_closed rhs <=>
    ht_sealed rhs [] /\ ALL (\x. MEM x (ht_tyvars (typeof rhs))) (ht_tmvars rhs)`;;

let ht_fp_side = new_definition
 `ht_fp_side (d:string#term option) <=>
    !rhs. SND d = SOME rhs ==> ht_fp_closed rhs`;;

let ht_fp_plan = new_definition
 `ht_fp_plan pins whole <=>
    ALL ht_fp_side whole /\ LENGTH pins < 2 EXP 64 /\
    MAP ht_pin_text pins = MAP ht_fp_row (REVERSE whole) /\
    ht_mf_unique (MAP SND (MAP FST pins))`;;

let ht_fp_fits = new_definition
 `ht_fp_fits (d:string#term option) e <=>
    FST d = FST e /\ (SND d = NONE \/ SND d = SOME (SND e))`;;

let ht_fp_progress = new_definition
 `ht_fp_progress whole env rest <=>
    ?past. whole = APPEND (REVERSE rest) past /\ ALL2 ht_fp_fits past env`;;

let ht_fp_exact = new_definition
 `ht_fp_exact (d:string#term) = (FST d,SOME(SND d))`;;

let HT_FP_EXACT = prove
 (`!small env. ALL2 ht_fp_fits (MAP ht_fp_exact small) env <=> small = env`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN MP_TAC(ISPEC `env:(string#term)list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `d:string#term`
    (X_CHOOSE_THEN `ds:(string#term)list` SUBST1_TAC))) THEN
  ASM_REWRITE_TAC[MAP;ALL2;ht_fp_fits;ht_fp_exact;NOT_CONS_NIL;CONS_11;option_DISTINCT;option_INJ] THEN
  MESON_TAC[PAIR]);;

let HT_FP_NAMES = prove
 (`!past env. ALL2 ht_fp_fits past env ==>
    LENGTH past = LENGTH env /\ MAP FST past = MAP FST env`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN MP_TAC(ISPEC `env:(string#term)list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `d:string#term`
    (X_CHOOSE_THEN `ds:(string#term)list` SUBST1_TAC))) THEN
  ASM_REWRITE_TAC[MAP;ALL2;ht_fp_fits;LENGTH;CONS_11] THEN ASM_MESON_TAC[]);;

let HT_FP_START = prove
 (`!whole. ht_fp_progress whole [] (REVERSE whole)`,
  REWRITE_TAC[ht_fp_progress;REVERSE_REVERSE] THEN GEN_TAC THEN
  EXISTS_TAC `[]:(string#term option)list` THEN REWRITE_TAC[ALL2;APPEND_NIL]);;

let HT_FP_END = prove
 (`!whole env. ht_fp_progress whole env [] <=> ALL2 ht_fp_fits whole env`,
  REWRITE_TAC[ht_fp_progress;REVERSE;APPEND] THEN MESON_TAC[]);;

let HT_FP_ADVANCE = prove
 (`!whole env name spec rhs rest.
    ht_fp_progress whole env (CONS (name,spec) rest) /\
    (spec = NONE \/ spec = SOME rhs) ==>
    ht_fp_progress whole (CONS (name,rhs) env) rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_fp_progress;REVERSE;GSYM APPEND_ASSOC;APPEND] THEN
  STRIP_TAC THEN EXISTS_TAC `CONS (name:string,spec:term option) past` THEN
  ASM_REWRITE_TAC[ALL2;ht_fp_fits]);;

let HT_FP_BACK = prove
 (`!whole env name rhs rest.
    ht_fp_progress whole (CONS (name,rhs) env) rest ==>
    ?spec. ht_fp_progress whole env (CONS (name,spec) rest) /\ (spec = NONE \/ spec = SOME rhs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_fp_progress;REVERSE;GSYM APPEND_ASSOC;APPEND] THEN
  DISCH_THEN(X_CHOOSE_THEN `past:(string#term option)list` MP_TAC) THEN
  MP_TAC(ISPEC `past:(string#term option)list` list_CASES) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ALL2;ht_fp_fits] THEN MESON_TAC[]);;

let HT_FP_LENGTH = prove
 (`!pins whole env rest.
    ht_fp_plan pins whole /\ ht_fp_progress whole env rest ==>
    LENGTH pins = LENGTH env + LENGTH rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_fp_plan;ht_fp_progress] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_FP_NAMES) THEN
  FIRST_ASSUM (MP_TAC o AP_TERM `LENGTH:(num list#num list#num list)list->num`) THEN
  ASM_REWRITE_TAC[LENGTH_MAP;LENGTH_REVERSE;LENGTH_APPEND;ADD_SYM]);;

let HT_FP_TEXT = prove
 (`!ds. MAP FST (MAP ht_fp_row ds) = MAP ht_text (MAP FST ds)`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;MAP;ht_fp_row] THEN
  MAP_EVERY X_GEN_TAC [`name:string`;`body:term option`] THEN
  MP_TAC(ISPEC `body:term option` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_fp_format;ht_declaration_pin] THEN SIMP_TAC[]);;

let ht_fp_next_spec =
 `!pins whole env name body rest.
    ht_fp_plan pins whole /\ ht_fp_progress whole env (CONS (name,body) rest) ==>
    LENGTH env < LENGTH pins /\ ht_fresh env name /\ ht_fp_side (name,body) /\
    ht_pin_text (EL (LENGTH env) pins) = ht_fp_format body name`;;

let HT_FP_NEXT = prove
 (ht_fp_next_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> ASSUME_TAC(MATCH_MP HT_FP_LENGTH h) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_fp_plan;ht_fp_progress] h)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_FP_NAMES) THEN
  SUBGOAL_THEN `LENGTH (env:(string#term)list) < LENGTH(pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `REVERSE (whole:(string#term option)list) =
    APPEND (REVERSE past) (CONS (name,body) rest)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REVERSE_APPEND;REVERSE_REVERSE];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_MANIFEST_FRESH THEN MAP_EVERY EXISTS_TAC
      [`pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`;
       `MAP ht_text (MAP FST (rest:(string#term option)list))`] THEN
    ASM_REWRITE_TAC[HT_FP_TEXT;MAP_APPEND;MAP;REVERSE_APPEND;REVERSE_REVERSE;GSYM MAP_REVERSE] THEN
    MP_TAC(ISPEC `body:term option` (cases "option")) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ht_fp_row;ht_fp_format;ht_declaration_pin];
    UNDISCH_TAC `ALL ht_fp_side whole` THEN ASM_REWRITE_TAC[REVERSE;ALL_APPEND;ALL] THEN MESON_TAC[];
    FIRST_ASSUM (MP_TAC o AP_TERM `EL (LENGTH(env:(string#term)list)):
      (num list#num list#num list)list->num list#num list#num list`) THEN
    ASM_SIMP_TAC[MAP_APPEND;EL_APPEND;LENGTH_MAP;LENGTH_REVERSE;LT_REFL;SUB_REFL;MAP;EL;HD;EL_MAP;
      REVERSE_APPEND;REVERSE_REVERSE;ht_fp_row]]);;

let HT_FP_LAST = prove
 (`!pins whole env name rhs rest.
    ht_fp_plan pins whole /\ ht_fp_progress whole (CONS (name,rhs) env) rest ==>
    LENGTH env < LENGTH pins /\ ht_fresh env name /\
    ?body. (body = NONE \/ body = SOME rhs) /\
           ht_pin_text (EL (LENGTH env) pins) = ht_fp_format body name`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `body:term option` STRIP_ASSUME_TAC o MATCH_MP HT_FP_BACK)) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_FP_NEXT (CONJ h k)))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `body:term option` THEN ASM_REWRITE_TAC[]);;

let HT_FLEX_EXACT = prove
 (`!env. ht_history env ==>
     ALL ht_fp_side (MAP ht_fp_exact env) /\
     MAP ht_fp_row (REVERSE (MAP ht_fp_exact env)) = MAP ht_declaration_pin (REVERSE env)`,
  REWRITE_TAC[MAP_REVERSE] THEN
  SUBGOAL_THEN `!env. MAP ht_fp_row (MAP ht_fp_exact env) = MAP ht_declaration_pin env` ASSUME_TAC THENL
   [MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[MAP;ht_fp_row;ht_fp_exact;ht_fp_format;PAIR] THEN
    SIMP_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_history;ALL;MAP;ht_fp_side;ht_fp_exact;option_INJ;
    ht_fp_closed;HT_SEALED_RHS;ht_intro] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

let HT_FP_HISTORY = prove
 (`!env pins. ht_history env /\ LENGTH pins < 2 EXP 64 /\
    MAP ht_pin_text pins = MAP ht_declaration_pin (REVERSE env) /\
    ht_mf_unique (MAP SND (MAP FST pins)) ==> ht_fp_plan pins (MAP ht_fp_exact env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_FLEX_EXACT) THEN
  ASM_REWRITE_TAC[ht_fp_plan]);;
