(* The resolved reference kernel computes a single conclusion or rejects.
   Alpha-conversion and substitution have the upstream Model meaning. *)
needs "../proof/parser.ml";;

let ht_app = new_recursive_definition term_RECURSION
 `(ht_app (Var s ty) = NONE) /\
  (ht_app (Equal ty) = NONE) /\ (ht_app (Select ty) = NONE) /\
  (ht_app (Comb f x) = SOME(f,x)) /\ (ht_app (Abs s ty body) = NONE)`;;

let ht_var = new_recursive_definition term_RECURSION
 `(ht_var (Var s ty) = SOME(s,ty)) /\
  (ht_var (Equal ty) = NONE) /\ (ht_var (Select ty) = NONE) /\
  (ht_var (Comb f x) = NONE) /\ (ht_var (Abs s ty body) = NONE)`;;

let ht_lambda = new_recursive_definition term_RECURSION
 `(ht_lambda (Var s ty) = NONE) /\
  (ht_lambda (Equal ty) = NONE) /\ (ht_lambda (Select ty) = NONE) /\
  (ht_lambda (Comb f x) = NONE) /\ (ht_lambda (Abs s ty body) = SOME(s,ty,body))`;;

let HT_APP = prove
 (`!t f x. ht_app t = SOME(f,x) <=> t = Comb f x`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_app;option_DISTINCT;option_INJ;PAIR_EQ;term_INJ;term_DISTINCT]);;

let HT_VAR = prove
 (`!t s ty. ht_var t = SOME(s,ty) <=> t = Var s ty`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_var;option_DISTINCT;option_INJ;PAIR_EQ;term_INJ;term_DISTINCT]);;

let HT_LAMBDA = prove
 (`!t s ty b. ht_lambda t = SOME(s,ty,b) <=> t = Abs s ty b`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_lambda;option_DISTINCT;option_INJ;PAIR_EQ;term_INJ;term_DISTINCT]);;

let ht_dest_eq = new_definition
 `ht_dest_eq tm =
    ht_bind (ht_app tm)
     (\p. ht_bind (ht_app (FST p))
      (\q. if FST q = Equal(typeof(SND q)) then SOME(SND q,SND p) else NONE))`;;

let HT_DEST_EQ = prove
 (`!tm l r. ht_dest_eq tm = SOME(l,r) <=> tm = (l === r)`,
  REWRITE_TAC[ht_dest_eq;HT_BIND;EXISTS_PAIR_THM;HT_APP;HT_OPTION_GUARD;
              option_INJ;PAIR_EQ;equation] THEN MESON_TAC[]);;

let ht_red = new_definition
 `ht_red tm =
    ht_bind (ht_app tm)
     (\p. ht_bind (ht_lambda (FST p))
      (\q. if SND p = Var (FST q) (FST(SND q)) /\ ht_wt (SND(SND q))
           then SOME(SND(SND q)) else NONE))`;;

let HT_RED = prove
 (`!tm b. ht_red tm = SOME b <=>
    ?s ty. tm = Comb (Abs s ty b) (Var s ty) /\ welltyped b`,
  REWRITE_TAC[ht_red;HT_BIND;EXISTS_PAIR_THM;HT_APP;HT_LAMBDA;HT_OPTION_GUARD;
              HT_WT;option_INJ] THEN MESON_TAC[]);;

let ht_lookup = new_definition
 `ht_lookup (db:(term list#term)list) i =
   if i < LENGTH db then SOME(EL i db) else NONE`;;

let HT_LOOKUP = prove
 (`!db i h p. ht_lookup db i = SOME(h,p) <=> ht_get db i h p`,
  REWRITE_TAC[ht_lookup;HT_OPTION_GUARD;ht_get;option_INJ]);;

let ht_eqoperand = new_definition
 `ht_eqoperand db i =
   ht_bind (ht_lookup db i)
    (\p. ht_bind (ht_dest_eq(SND p)) (\lr. SOME(FST p,lr)))`;;

let HT_EQOPERAND = prove
 (`!db i h l r. ht_eqoperand db i = SOME(h,l,r) <=> ht_get db i h (l === r)`,
  REWRITE_TAC[ht_eqoperand;HT_BIND;EXISTS_PAIR_THM;HT_LOOKUP;HT_DEST_EQ;
              option_INJ;PAIR_EQ] THEN MESON_TAC[]);;


let ht_typevar = new_recursive_definition type_RECURSION
 `(ht_typevar (Tyvar x) <=> T) /\ (ht_typevar Bool <=> F) /\
  (ht_typevar Ind <=> F) /\ (ht_typevar (Fun a b) <=> F)`;;

let HT_TYPEVAR = prove
 (`!ty. ht_typevar ty <=> ?x. ty = Tyvar x`,
  MATCH_MP_TAC type_INDUCT THEN
  REWRITE_TAC[ht_typevar;type_INJ;type_DISTINCT] THEN MESON_TAC[]);;

let ht_replacement = new_recursive_definition term_RECURSION
 `(ht_replacement (Var s ty) t <=> ht_wt t /\ typeof t = ty) /\
  (ht_replacement (Equal ty) t <=> F) /\ (ht_replacement (Select ty) t <=> F) /\
  (ht_replacement (Comb f x) t <=> F) /\ (ht_replacement (Abs s ty b) t <=> F)`;;

let HT_REPLACEMENT = prove
 (`!s t. ht_replacement s t <=> ?x ty. s = Var x ty /\ t has_type ty`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_replacement;HT_HAS_TYPE;term_INJ;term_DISTINCT] THEN MESON_TAC[]);;

let HT_SUBST_CHECK = prove
 (`!sub. ALL (\p. ht_replacement (SND p) (FST p)) sub <=>
     !s t. MEM (t,s) sub ==> ?x ty. s = Var x ty /\ t has_type ty`,
  REWRITE_TAC[GSYM ALL_MEM;FORALL_PAIR_THM;HT_REPLACEMENT] THEN MESON_TAC[]);;

let HT_TYSUBST_CHECK = prove
 (`!tys. ALL (\p:type#type. ht_typevar(SND p)) tys <=>
     !s t. MEM (t,s) tys ==> ?x. s = Tyvar x`,
  REWRITE_TAC[GSYM ALL_MEM;FORALL_PAIR_THM;HT_TYPEVAR] THEN MESON_TAC[]);;

let ht_eval = new_recursive_definition ht_rule_RECURSION
 `(ht_eval (HRefl t) db =
     if ht_wt t then SOME([],t === t) else NONE) /\
  (ht_eval (HAssume t) db =
     if ht_wt t /\ typeof t = Bool then SOME([t],t) else NONE) /\
  (ht_eval (HBeta t) db =
     ht_bind (ht_red t) (\b. SOME([],t === b))) /\
  (ht_eval (HTrans i j) db =
     ht_bind (ht_eqoperand db i) (\(a,l,u).
     ht_bind (ht_eqoperand db j) (\(b,v,r).
       if ACONV u v then SOME(TERM_UNION a b,l === r) else NONE))) /\
  (ht_eval (HComb i j) db =
     ht_bind (ht_eqoperand db i) (\(a,f,g).
     ht_bind (ht_eqoperand db j) (\(b,x,y).
       if ht_wt(Comb f x) then SOME(TERM_UNION a b,Comb f x === Comb g y)
       else NONE))) /\
  (ht_eval (HAbs t i) db =
     ht_bind (ht_var t) (\(x,ty).
     ht_bind (ht_eqoperand db i) (\(h,l,r).
       if EX (VFREE_IN t) h then NONE else SOME(h,Abs x ty l === Abs x ty r)))) /\
  (ht_eval (HEqmp i j) db =
     ht_bind (ht_eqoperand db i) (\(a,l,p).
     ht_bind (ht_lookup db j) (\(b,m).
       if ACONV l m then SOME(TERM_UNION a b,p) else NONE))) /\
  (ht_eval (HDeduct i j) db =
     ht_bind (ht_lookup db i) (\(a,l).
     ht_bind (ht_lookup db j) (\(b,r).
       SOME(TERM_UNION (FILTER ((~) o ACONV r) a) (FILTER ((~) o ACONV l) b),
            l === r)))) /\
  (ht_eval (HInst i sub) db =
     ht_bind (ht_lookup db i) (\(a,l).
       if ALL (\p. ht_replacement (SND p) (FST p)) sub then
       SOME(MAP (VSUBST sub) a,VSUBST sub l) else NONE)) /\
  (ht_eval (HType i tys) db =
     ht_bind (ht_lookup db i) (\(a,l).
       if ALL (\p. ht_typevar(SND p)) tys then
       SOME(MAP (INST tys) a,INST tys l) else NONE))`;;


let HT_NEG_OPTION = prove
 (`!b r x. (if b then NONE else r) = SOME x <=> ~b /\ r = SOME x`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]);;

let HT_EVAL = prove
 (`!r db h p. ht_eval r db = SOME(h,p) <=> ht_step r db h p`,
  MATCH_MP_TAC ht_rule_INDUCT THEN
  REWRITE_TAC[ht_eval;ht_step;HT_BIND;EXISTS_PAIR_THM;HT_OPTION_GUARD;HT_NEG_OPTION;
              HT_EQOPERAND;HT_LOOKUP;HT_RED;HT_VAR;HT_SUBST_CHECK;HT_TYSUBST_CHECK;
              option_INJ;PAIR_EQ;HT_HAS_TYPE] THEN
  REWRITE_TAC[HT_WT] THEN REPEAT CONJ_TAC THEN MESON_TAC[]);;


let ht_replay = new_recursive_definition list_RECURSION
 `(ht_replay [] db = ht_lookup db 0) /\
  (ht_replay (CONS ins tail) db =
     if ht_eval (FST ins) db = SOME(SND ins)
     then ht_replay tail (CONS (SND ins) db)
     else NONE)`;;

let HT_REPLAY_EXACT = prove
 (`!ins db h p. ht_replay ins db = SOME(h,p) <=> ht_run ins db (h,p)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_replay;ht_run;HT_LOOKUP;HT_OPTION_GUARD] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`FST(h:ht_rule#term list#term)`;`db:(term list#term)list`;
                `FST(SND(h:ht_rule#term list#term))`;`SND(SND(h:ht_rule#term list#term))`]
                HT_EVAL) THEN REWRITE_TAC[PAIR] THEN MESON_TAC[]);;

let ht_check = new_definition
 `ht_check bs = ht_bind (ht_resolve bs) (\ins. ht_replay ins [])`;;

let HT_CHECK_EXACT = prove
 (`!bs h p. ht_check bs = SOME(h,p) <=> ht_pure bs h p`,
  REWRITE_TAC[ht_check;HT_BIND;HT_REPLAY_EXACT;HT_RESOLVED_PURE]);;

let HT_CHECK_SOUND = prove
 (`!bs h p. ht_check bs = SOME(h,p) ==> h |- p`,
  REWRITE_TAC[HT_CHECK_EXACT] THEN MESON_TAC[HT_PURE_SOUND]);;

let HT_CHECK_UNIQUE = prove
 (`!bs h p k q. ht_pure bs h p /\ ht_pure bs k q ==> h = k /\ p = q`,
  REWRITE_TAC[GSYM HT_CHECK_EXACT] THEN MESON_TAC[option_INJ;PAIR_EQ]);;

let HT_CHECK_EXAMPLE = REWRITE_RULE[GSYM HT_CHECK_EXACT] HT_NATIVE_EXAMPLE;;
