(* The internal graph also stores Ind and incomplete type spines.
   The invariant for externally addressable slots is stronger. *)
needs "../proof/full_stream.ml";;

let ht_type_slots = new_definition
 `ht_type_slots ds tys <=> ALL (ht_type_ok (ht_arity ds)) tys`;;

let HT_TYPE_SLOTS_RETAIN = prove
 (`!ds more tys. ht_retains more ds /\ ht_type_slots ds tys ==> ht_type_slots more tys`,
  REWRITE_TAC[ht_type_slots;GSYM ALL_MEM] THEN MESON_TAC[HT_RETAIN_TYPE]);;

let HT_TYPE_SLOTS_LOOKUP = prove
 (`!ds tys i. ht_type_slots ds tys /\ i < LENGTH tys ==>
    ht_type_ok (ht_arity ds) (EL i tys) /\ ~(EL i tys = Ind)`,
  REWRITE_TAC[ht_type_slots;GSYM ALL_MEM] THEN MESON_TAC[MEM_EL;HT_NO_IND]);;

let HT_READ_PARAMETERS_PROPER = prove
 (`!ds tys n args xs tail.
    ht_type_slots ds tys /\ ht_read_parameters tys n args = SOME(xs,tail) ==>
    ALL (ht_type_ok (ht_arity ds)) xs`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ht_read_parameters;HT_BIND;option_INJ;PAIR_EQ;EXISTS_PAIR_THM;FST;SND;HT_READ_INDEX] THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun h -> rhs(concl h) = `xs:type list`)) THEN
  REWRITE_TAC[ALL] THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_index]) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_TYPE_SLOTS_LOOKUP];
    FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`p2:num list`;`p2':num list`] THEN ASM_REWRITE_TAC[]]);;

let HT_RESOLVE_PROPER = prove
 (`!ops (name:string) args ty.
    ht_resolve_constructor ops name args = SOME ty ==>
    ?k. MEM (name,k,LENGTH args) ops /\ ty = ht_tyapp k args`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_resolve_constructor;option_DISTINCT;MEM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[HT_OPTION_GUARD;option_INJ] THENL
   [STRIP_TAC THEN EXISTS_TAC `FST(SND(h:string#num#num))` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[PAIR];ASM_MESON_TAC[]]);;

let HT_FUN_PROPER = prove
 (`!sigty xs. ALL (ht_type_ok sigty) xs /\ LENGTH xs = 2 ==>
    ht_type_ok sigty (Fun (HD xs) (HD(TL xs)))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH;ALL;ARITH] THEN
  STRUCT_CASES_TAC (ISPEC `t:type list` (cases "list")) THEN
  REWRITE_TAC[LENGTH;ALL;HD;TL;ARITH] THEN MESON_TAC[ht_type_ok_RULES]);;

let HT_FULL_TYPE_PROPER = prove
 (`!ds tys line ty. ht_type_slots ds tys /\ ht_full_type ds tys line = SOME ty ==>
    ht_type_ok (ht_arity ds) ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_full_type] THEN
  ASM_CASES_TAC `line:num list = []` THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  ASM_CASES_TAC `HD(line:num list) = 97` THENL
   [ASM_REWRITE_TAC[HT_BIND;option_INJ] THEN MESON_TAC[ht_type_ok_RULES];ALL_TAC] THEN
  ASM_REWRITE_TAC[HT_OPTION_GUARD;HT_BIND;EXISTS_PAIR_THM;FST;SND] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun g ->
    ASSUME_TAC (MATCH_MP HT_READ_PARAMETERS_PROPER (CONJ h g)))) THEN
  FIRST_X_ASSUM (MP_TAC o check (is_cond o lhs o concl)) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ]) THENL
   [MESON_TAC[ht_type_ok_RULES];ASM_MESON_TAC[HT_FUN_PROPER];
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_RESOLVE_PROPER) THEN ASM_REWRITE_TAC[HT_TYPE_OK_APP] THEN
    ASM_MESON_TAC[GSYM ALL_MEM;HT_ARITY_MEMBER]]);;

let HT_TYPE_SLOTS_APPEND = prove
 (`!ds tys line ty. ht_type_slots ds tys /\ ht_full_type ds tys line = SOME ty ==>
    ht_type_slots ds (CONS ty tys)`,
  REWRITE_TAC[ht_type_slots;ALL] THEN MESON_TAC[HT_FULL_TYPE_PROPER;ht_type_slots]);;

let HT_TYPE_SLOTS_RECORD = prove
 (`!policy ds tys tms db names req xs ty.
    ht_type_slots ds tys /\ ht_full_type ds tys (CONS 98 xs) = SOME ty ==>
    ht_full_record policy (CONS 98 xs) (ds,tys,tms,db,names,req) =
    SOME(ds,CONS ty tys,tms,db,names,req)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun g ->
    ASSUME_TAC (MATCH_MP HT_FULL_TYPE_PROPER (CONJ h g)))) THEN
  ASM_REWRITE_TAC[ht_full_record;ht_kind;HD;NOT_CONS_NIL;ht_bind;ARITH]);;

let HT_TYPE_SLOTS_STEP = prove
 (`!policy line st ds tys tms db names req.
    ht_full_live policy st /\
    ht_full_record policy line st = SOME(ds,tys,tms,db,names,req) ==>
    ht_type_slots ds tys /\ (!i. i < LENGTH tys ==> ~(EL i tys = Ind))`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[ht_full_live] o MATCH_MP HT_FULL_RECORD) THEN
  ASM_MESON_TAC[ht_type_slots;HT_TYPE_SLOTS_LOOKUP]);;
