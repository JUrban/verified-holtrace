(* The extra flag selects the newest definition as the source of a
   pending claim. A new inference can supersede an unclaimed definition.
   Declarations leave both kinds of pending claim alone. *)
needs "../proof/opaque_term.ml";;

let ht_newest_claim = new_recursive_definition list_RECURSION
 `(ht_newest_claim [] hp <=> F) /\
  (ht_newest_claim (CONS d env) hp <=> ht_matches ([],ht_defeq (FST d) (SND d)) hp)`;;

let ht_opaque_claim = new_definition
 `ht_opaque_claim env fresh pending db hp <=>
    if fresh then ht_newest_claim env hp
    else ht_bind pending (\r. SOME(ht_set_step r db hp)) = SOME T`;;

let ht_opaque_live = new_definition
 `ht_opaque_live (env,fresh:bool,tys:type list,tms,db,names:(num list)list,pending) <=>
    ht_history env /\ ALL ht_wt tms /\ ALL (ht_in_scope env) tms /\
    ht_established env db /\ (!r. pending = SOME r ==> ht_legal env r) /\
    (fresh ==> pending = NONE /\ ~(env = []))`;;

let HT_NEWEST_CLAIM = prove
 (`!env k q. ht_newest_claim env (k,q) ==>
    ?name rhs. ht_origin env name = SOME rhs /\ ht_matches ([],ht_defeq name rhs) (k,q)`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ht_newest_claim;ht_origin;FORALL_PAIR_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`p1:string`;`p2:term`] THEN ASM_REWRITE_TAC[]);;

let ht_ledger = new_definition
 `ht_ledger allowed (env,fresh:bool,tys:type list,tms,db,names:(num list)list,pending) <=>
    ht_history env /\ ALL ht_wt tms /\ ALL (ht_in_scope env) tms /\
    ht_book allowed env db /\ (!r. pending = SOME r ==> ht_legal env r) /\
    (fresh ==> pending = NONE /\ ~(env = []))`;;

let HT_LEDGER_EMPTY = prove
 (`!st. ht_ledger (\p. F) st <=> ht_opaque_live st`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_ledger;HT_BOOK_EMPTY;ht_opaque_live]);;

let HT_LEDGER_PUBLISH = prove
 (`!allowed env fresh tys tms db names pending line k q.
    ht_ledger allowed (env,fresh,tys,tms,db,names,pending) /\
    ht_read_claim tms line = SOME(k,q) /\ ht_opaque_claim env fresh pending db (k,q)
    ==> ht_book allowed env (CONS (k,q) db)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ledger;ht_opaque_claim] THEN
  COND_CASES_TAC THEN REWRITE_TAC[HT_BIND;option_INJ] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> ASSUME_TAC(MATCH_MP HT_SCOPE_CLAIM (CONJ h th)))) THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_NEWEST_CLAIM) THEN
    MATCH_MP_TAC HT_BOOK_DEF THEN
    MAP_EVERY EXISTS_TAC [`name:string`;`rhs:term`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_BOOK_RULE THEN EXISTS_TAC `x:ht_rule` THEN
    ASM_REWRITE_TAC[HT_PROJECTED] THEN ASM_MESON_TAC[]]);;

let HT_LEDGER_INSTALL = prove
 (`!allowed env fresh tys tms db names line name rhs.
    ht_ledger allowed (env,fresh,tys,tms,db,names,NONE) /\ ht_read_intro env tms line = SOME(name,rhs)
    ==> ht_ledger allowed (CONS (name,rhs) env,T,tys,tms,db,names,NONE)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ledger;ht_history;option_DISTINCT;NOT_CONS_NIL] THEN
  STRIP_TAC THEN SUBGOAL_THEN `ht_intro env name rhs` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_READ_INTRO THEN MAP_EVERY EXISTS_TAC [`tms:term list`;`line:num list`] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[HT_BOOK_WEAKEN] THEN MATCH_MP_TAC HT_SCOPE_LIST THEN
    ASM_MESON_TAC[ht_intro]]);;

let ht_opaque_advance = new_definition
 `ht_opaque_advance line (env,fresh,tys,tms,db,names,pending) =
    if line = [] then NONE
    else if ht_kind line = 1 then
      ht_bind (ht_read_tyline tys line)
        (\ty. SOME(env,fresh,CONS ty tys,tms,db,names,pending))
    else if ht_kind line = 2 then
      ht_bind (ht_opaque_term env tys tms line)
        (\tm. SOME(env,fresh,tys,CONS tm tms,db,names,pending))
    else if ht_kind line = 3 then
      ht_bind (ht_read_claim tms line)
        (\hp. if ht_opaque_claim env fresh pending db hp
              then SOME(env,F,tys,tms,CONS hp db,names,NONE) else NONE)
    else if ht_kind line = 4 then
      ht_bind (ht_read_name (LENGTH db) names line)
        (\name. SOME(env,fresh,tys,tms,db,CONS name names,pending))
    else if ~(pending = NONE) then NONE
    else if HD line = 67 then
      ht_bind (ht_read_intro env tms line)
        (\d. SOME(CONS d env,T,tys,tms,db,names,NONE))
    else ht_bind (ht_read_inference tys tms (LENGTH db) line)
        (\r. if ht_named_permitted r
             then SOME(env,F,tys,tms,db,names,SOME r) else NONE)`;;

let ht_ledger_advance_spec =
 `!allowed line st st'. ht_ledger allowed st /\ ht_opaque_advance line st = SOME st'
               ==> ht_ledger allowed st'`;;

let HT_LEDGER_ADVANCE = prove
 (ht_ledger_advance_spec,
  REWRITE_TAC[FORALL_PAIR_THM;ht_opaque_advance] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;EXISTS_PAIR_THM;option_INJ;option_DISTINCT;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  TRY (FIRST_X_ASSUM (SUBST_ALL_TAC o check (fun h -> is_eq(concl h) &&
    rhs(concl h) = `NONE:ht_rule option`)) THEN
    FIRST_ASSUM (fun live -> FIRST_ASSUM (fun decl ->
      ASSUME_TAC (MATCH_MP HT_LEDGER_INSTALL (CONJ live decl)))) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (FIRST_ASSUM (fun live -> FIRST_ASSUM (fun claim -> FIRST_ASSUM (fun ok ->
    ASSUME_TAC(MATCH_MP HT_LEDGER_PUBLISH (CONJ live (CONJ claim ok))))))) THEN
  REPEAT(FIRST_X_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ledger] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_ledger`))) THEN
  ASM_REWRITE_TAC[ht_ledger;ALL;option_DISTINCT;option_INJ;NOT_CONS_NIL] THENL
   [ASM_MESON_TAC[HT_OPAQUE_TERM];
    GEN_TAC THEN DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[ht_legal] THEN
    FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> MATCH_ACCEPT_TAC (MATCH_MP HT_SCOPE_RULE (CONJ h th))))]);;

let HT_OPAQUE_ADVANCE =
  REWRITE_RULE[HT_LEDGER_EMPTY] (SPEC `\p:term. F` HT_LEDGER_ADVANCE);;

let HT_OPAQUE_INSTALL =
  REWRITE_RULE[HT_LEDGER_EMPTY] (SPEC `\p:term. F` HT_LEDGER_INSTALL);;

let HT_OPAQUE_PUBLISH =
  REWRITE_RULE[HT_LEDGER_EMPTY;HT_BOOK_EMPTY] (SPEC `\p:term. F` HT_LEDGER_PUBLISH);;
