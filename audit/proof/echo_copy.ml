(* The only way to emit an answer is S with an empty substitution,
   followed immediately by t! with no hypotheses. *)
needs "../../proof/echo_local.ml";;

let HT_ECHO_EMPTY = prove
 (`!t. VSUBST [] t = t`,
  MATCH_MP_TAC term_INDUCT THEN
  ASM_SIMP_TAC[VSUBST;REV_ASSOCD;FILTER;EX;LET_DEF;LET_END_DEF]);;

let HT_ECHO_INFER = prove
 (`!line tys tms n r. ht_echo_ref line /\ ht_read_inference tys tms n line = SOME r
    ==> ?i. r = HInst i []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_echo_ref;NOT_CONS_NIL;HD;TL] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[HT_BIND;EXISTS_PAIR_THM;option_INJ;SND]) MP_TAC) THEN
  SUBST_ALL_TAC (ASSUME `p2:num list = []`) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_MAG_HEAD o REWRITE_RULE[HT_READ_MAG]) THEN
  ASM_REWRITE_TAC[ht_read_inference;ht_sub_rule;ht_read_index;ARITH;
      ht_adjust;ht_bind;ht_read_pairs;ht_many;LENGTH;HD;TL] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_bind;option_DISTINCT;option_INJ;FST;SND;
      ht_read_pairs;ht_many;LENGTH]) THEN MESON_TAC[]);;

let HT_ECHO_SOURCE = prove
 (`!ds policy db i q. ht_full_claim policy ds db (HOrdinary(HInst i [])) [] q
      ==> ?p. MEM ([],p) db /\ ACONV p q`,
  REWRITE_TAC[ht_full_claim;HT_SET_STEP;ht_step;ht_get;ht_matches;EX;
              HT_ECHO_EMPTY;ALL;ALL_MAP;o_DEF] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBST_ALL_TAC(ASSUME `h = MAP (VSUBST []) a`) THEN
  SUBGOAL_THEN `a:term list = []` SUBST_ALL_TAC THENL
   [MP_TAC (ISPEC `a:term list` list_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC))) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ALL;MAP;EX]) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[MEM_EL]]);;

let HT_ECHO_TOP = prove
 (`!q tms hp. ht_read_claim (CONS q tms) [116;33] = SOME hp ==> hp = ([],q)`,
  REWRITE_TAC[ht_read_claim;ht_all_indices;LENGTH;ht_many;ht_read_index;ht_short;
     NOT_CONS_NIL;HD;TL;ht_bind;ARITH_EQ] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH;ht_bind] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_bind;option_DISTINCT;option_INJ;
    ht_many;MAP;EL;HD;FST;SND;ht_unlast;NOT_CONS_NIL;BUTLAST_CLAUSES;LAST_CLAUSES;ARITH])
  THEN MESON_TAC[]);;

let HT_ECHO_CLAIM = prove
 (`!policy ds tys q tms db names i u.
    ht_full_record policy [116;33] (ds,tys,CONS q tms,db,names,HOrdinary(HInst i [])) = SOME u
    ==> u = (ds,tys,CONS q tms,CONS ([],q) db,names,HIdle) /\
        ?p. MEM ([],p) db /\ ACONV p q`,
  REWRITE_TAC[ht_full_record;ht_kind;NOT_CONS_NIL;HD;ARITH;
              HT_BIND;HT_OPTION_GUARD;option_INJ] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (SUBST_ALL_TAC o MATCH_MP HT_ECHO_TOP) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[FST;SND]) THEN ASM_MESON_TAC[HT_ECHO_SOURCE]);;

let HT_ECHO_REF = prove
 (`!line policy ds tys tms db names req u. ht_echo_ref line /\
    ht_full_record policy line (ds,tys,tms,db,names,req) = SOME u ==>
    ht_full_replaceable req /\ ?i. u = (ds,tys,tms,db,names,HOrdinary(HInst i []))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_echo_ref] th)) MP_TAC) THEN
  ASM_REWRITE_TAC[ht_kind;ht_full_record;ARITH;HT_BIND;HT_OPTION_GUARD;option_INJ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT;HT_BIND;HT_OPTION_GUARD;option_INJ] THEN
  REPEAT STRIP_TAC THEN FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i ->
    STRIP_ASSUME_TAC(MATCH_MP HT_ECHO_INFER (CONJ h i)))) THEN
  EXISTS_TAC `i:num` THEN ASM_MESON_TAC[]);;

let HT_ECHO_LAST = prove
 (`!line policy ds tys tms db names req es hp.
    ~(line = []) /\ HD line = 82 /\
    ht_full_fold policy [line;[116;33]] (ds,tys,tms,db,names,req) = SOME(es,hp)
    ==> ht_full_replaceable req /\ es = ds`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[ht_full_fold;HT_BIND;EXISTS_PAIR_THM;ht_full_record;ht_kind;HD;
                  NOT_CONS_NIL;ARITH;ht_full_finish;HT_OPTION_GUARD;option_INJ;PAIR_EQ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT;HT_BIND;HT_OPTION_GUARD;
     EXISTS_PAIR_THM;option_INJ;PAIR_EQ] THEN MESON_TAC[]);;

let ht_echo_origin = new_definition
 `ht_echo_origin db q <=> ?p. MEM ([]:term list,p) db /\ ACONV p q`;;

let HT_ECHO_CHAIN = prove
 (`!db q ps. ht_echo_origin db q /\ ALL (ht_echo_origin (CONS ([],q) db)) ps ==>
             ALL (ht_echo_origin db) (CONS q ps)`,
  REWRITE_TAC[ALL;GSYM ALL_MEM;ht_echo_origin;MEM;PAIR_EQ;GSYM HT_LOCAL_ACONV] THEN
  MESON_TAC[]);;

let HT_ECHO_TYPE_STEP = prove
 (`!policy ds tms db names req u line src xs ys a.
    ht_signature ds /\ ht_retains ds src /\ ht_kind line = 1 /\ ht_local_type line /\
    ht_full_type src xs line = SOME a /\
    ht_full_record policy line (ds,APPEND xs ys,tms,db,names,req) = SOME u ==>
    u = (ds,APPEND (CONS a xs) ys,tms,db,names,req)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE LAND_CONV [ht_full_record]) THEN
  ASM_REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;option_INJ;APPEND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT;HT_BIND;HT_OPTION_GUARD;option_INJ] THEN
  ASM_MESON_TAC[HT_LOCAL_TYPE]);;

let HT_ECHO_TERM_STEP = prove
 (`!policy ds db names req u line tys us tms vs q.
    ht_kind line = 2 /\ ht_local_term line /\ ht_full_term tys tms line = SOME q /\
    ht_full_record policy line (ds,APPEND tys us,APPEND tms vs,db,names,req) = SOME u ==>
    u = (ds,APPEND tys us,APPEND (CONS q tms) vs,db,names,req)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE LAND_CONV [ht_full_record]) THEN
  ASM_REWRITE_TAC[ARITH;APPEND] THEN COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT;HT_BIND;HT_OPTION_GUARD;option_INJ] THEN ASM_MESON_TAC[HT_LOCAL_TERM]);;

needs "../../proof/intro_front.ml";;
