(* The C checker uses the actual term language of the current
   theory, including both functions of each earlier subset type. *)
needs "../../proof/typed_reader.ml";;
needs "../outer-proof/opaque_origin.ml";;

let HT_TD_ENV_FRESH = prove
 (`!ds n. ht_symbol_fresh ds n ==> ht_fresh (ht_td_env ds) n`,
  REWRITE_TAC[ht_symbol_fresh;ht_fresh] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_td_env;ht_symbols;MAP;MEM] THEN
  STRUCT_CASES_TAC (SPEC `h:ht_entry` (cases "ht_entry")) THEN
  ASM_REWRITE_TAC[ht_td_const;ht_schemes;APPEND;MEM;MAP;FST] THEN ASM_MESON_TAC[]);;

let HT_TD_C_SCOPE = prove
 (`!ds tms i l r.
    ALL ht_wt tms /\ ALL (ht_in_language ds) tms /\ ht_slot tms i (l === r)
    ==> ht_wt r /\ ht_in_language ds r`,
  REWRITE_TAC[GSYM ALL_EL;ht_slot] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM (MP_TAC o SPEC `LENGTH(tms:term list)-1-i`)) THEN
  ASM_REWRITE_TAC[equation;ht_in_language;ht_wt] THEN
  SUBGOAL_THEN `LENGTH(tms:term list)-1-i < LENGTH tms` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let HT_TD_C_RECORD = prove
 (`!ds tys tms db labels req policy name rhs i args.
    ht_full_replaceable req /\ ht_can_declare ds (HDefine name rhs) /\
    ht_decode_slot (LENGTH tms) args = SOME(i,ht_text name) /\
    ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs) ==>
    ht_full_record policy (CONS 67 args) (ds,tys,tms,db,labels,req) =
    SOME(CONS (HDefine name rhs) ds,tys,tms,db,labels,HIntroduce (HDefine name rhs) (ht_defeq name rhs))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_DECODE_SLOT] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP (ISPEC `tms:term list` HT_ABS_SLOT) (CONJ h k)))) THEN
  SUBGOAL_THEN `ht_full_define tms args = SOME(HDefine name rhs)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_full_define;HT_BIND;HT_READ_INDEX;EXISTS_PAIR_THM;HT_SYMBOL;
      HT_OPTION_GUARD;HT_DEST_EQ;option_INJ;option_DISTINCT;PAIR_EQ] THEN
    MAP_EVERY EXISTS_TAC [`d:num`;`ht_text name`] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `name:string` THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_symbol_fresh] o GEN_REWRITE_RULE I [ht_can_declare]) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`Var (ht_user name) (typeof rhs)`;`rhs:term`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_full_record;ht_kind;ht_full_install;NOT_CONS_NIL;HD;TL;ht_bind;
    ht_entry_facts;ARITH]);;

let HT_TD_C_BODY = prove
 (`!ds tys tms db labels req policy name rhs i xs ys tm.
    ht_full_live policy (ds,tys,tms,db,labels,req) /\ ht_full_replaceable req /\
    ht_symbol_fresh ds name /\ MAP val (ys:byte list) = ht_text name /\ rhs = ht_fz_rhs name tms xs /\
    ht_fz_valid T (ht_td_env ds) name [] tm /\ ht_slot tms i tm /\
    ht_decode_slot (LENGTH tms) (MAP val xs) = SOME(i,MAP val ys) ==>
    ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs) /\
    ht_full_record policy (CONS 67 (MAP val xs)) (ds,tys,tms,db,labels,req) =
    SOME(CONS (HDefine name rhs) ds,tys,tms,db,labels,HIntroduce (HDefine name rhs) (ht_defeq name rhs))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_full_live] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ht_td_env ds`;`name:string`;`NONE:term option`;`[]:int16 list`;`tm:term`] HT_FZ_INTRO_CASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_fp_format;ht_fp_side;SND;FST;MAP;option_DISTINCT];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:term` (CONJUNCTS_THEN2 SUBST_ALL_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(SPECL [`name:string`;`tms:term list`;`xs:byte list`;`i:num`;`r:term`] HT_FZ_RHS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_TAC] THEN
  MP_TAC(SPECL [`ds:ht_entry list`;`tms:term list`;`i:num`;`Var (ht_user name) (typeof r)`;`r:term`] HT_TD_C_SCOPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[HT_SEALED_RHS] o GEN_REWRITE_RULE I [ht_fp_closed]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TD_C_RECORD THEN EXISTS_TAC `i:num` THEN
  ASM_REWRITE_TAC[ht_can_declare] THEN ASM_MESON_TAC[]);;

let ht_td_install_spec =
 `!pc entry stack ra ctx symbols nc ds tms names types nodes pin leftn name rhs
    nb tb mb ptr a bs b ys tbl req tys db labels policy.
    ht_full_live policy (ds,tys,tms,db,labels,req) /\ ht_full_replaceable req /\
    ht_symbol_fresh ds name /\ MAP val ys = ht_text name /\ rhs = ht_fz_rhs name tms bs ==>
    ensures x86
     (\s. ht_ou_live pc stack ra ctx symbols nc (ht_td_env ds) tms names types nodes pin leftn s /\
          ht_oc_ready T pc entry stack ctx pin nb tb mb ptr [] names types nodes tms s /\
          ht_fz_more T stack ctx pin name (ht_td_env ds) tms names types nodes s /\
          ht_ox_source T pc stack ctx pin a bs b ys tbl (LENGTH tms) s /\
          read RIP s = word(pc+422) /\
          read RSP s = stack /\ read RDI s = a /\ read RSI s = word(LENGTH bs))
     (\s. ht_ou_result stack ra ctx symbols nc (ht_td_env ds) tms pin leftn name rhs s /\
          (read RAX s = word 1 ==> ht_full_record policy (CONS 67 (MAP val bs)) (ds,tys,tms,db,labels,req) =
             SOME(CONS (HDefine name rhs) ds,tys,tms,db,labels,HIntroduce (HDefine name rhs) (ht_defeq name rhs))))
     (ht_ou_frame stack ctx symbols nc)`;;

let HT_TD_INSTALL = prove
 (ht_td_install_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  let args,_ = strip_forall ht_td_install_spec in
  MATCH_MP_TAC(SPECL (map (fun i -> el i args) (0--6) @ [`ht_td_env ds`] @
    map (fun i -> el i args) (8--19) @ [`[]:int16 list`] @ map (fun i -> el i args) (20--24) @
    [`ht_full_record policy (CONS 67 (MAP val (bs:byte list))) (ds,tys,tms,db,labels,req) =
      SOME(CONS (HDefine name rhs) ds,tys,tms,db,labels,HIntroduce (HDefine name rhs) (ht_defeq name rhs))`])
    HT_OU_INTRODUCE) THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL [MATCH_MP_TAC HT_TD_ENV_FRESH THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_TD_C_BODY THEN
  MAP_EVERY EXISTS_TAC [`ys:byte list`;`tm:term`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC);;
