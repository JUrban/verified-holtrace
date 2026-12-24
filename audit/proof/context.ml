(* Transparent, nonrecursive definitions with closed, pure HOL expansions.
   Claims and output of this reader are interpreted after unfolding. *)
needs "../proof/calculate.ml";;

let ht_scoped = new_recursive_definition term_RECURSION
 `(ht_scoped (Var s ty) vs <=> MEM (Var s ty) vs) /\
  (ht_scoped (Equal ty) vs <=> T) /\ (ht_scoped (Select ty) vs <=> T) /\
  (ht_scoped (Comb f x) vs <=> ht_scoped f vs /\ ht_scoped x vs) /\
  (ht_scoped (Abs s ty b) vs <=> ht_scoped b (CONS (Var s ty) vs))`;;

let HT_SCOPED = prove
 (`!tm vs. ht_scoped tm vs <=>
     !s ty. VFREE_IN (Var s ty) tm ==> MEM (Var s ty) vs`,
  MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_scoped;VFREE_IN;term_DISTINCT;MEM] THEN
  REPEAT CONJ_TAC THEN REPEAT (GEN_TAC ORELSE DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[MEM] THEN MESON_TAC[]);;

let HT_CLOSED = prove
 (`!tm. ht_scoped tm [] <=> !s ty. ~VFREE_IN (Var s ty) tm`,
  REWRITE_TAC[HT_SCOPED;MEM]);;

let ht_tyvars = new_recursive_definition type_RECURSION
 `(ht_tyvars (Tyvar x) = [x]) /\ (ht_tyvars Bool = []) /\
  (ht_tyvars Ind = []) /\
  (ht_tyvars (Fun a b) = APPEND (ht_tyvars a) (ht_tyvars b))`;;

let ht_tmvars = new_recursive_definition term_RECURSION
 `(ht_tmvars (Var s ty) = ht_tyvars ty) /\
  (ht_tmvars (Equal ty) = ht_tyvars ty) /\
  (ht_tmvars (Select ty) = ht_tyvars ty) /\
  (ht_tmvars (Comb f x) = APPEND (ht_tmvars f) (ht_tmvars x)) /\
  (ht_tmvars (Abs s ty b) = APPEND (ht_tyvars ty) (ht_tmvars b))`;;

let ht_rhs = new_definition
 `ht_rhs ty b <=> ht_wt b /\ typeof b = ty /\ ht_scoped b [] /\
                   ALL (\x. MEM x (ht_tyvars ty)) (ht_tmvars b)`;;

let HT_RHS = prove
 (`!ty b. ht_rhs ty b <=>
    b has_type ty /\ (!s t. ~VFREE_IN (Var s t) b) /\
    (!x. MEM x (ht_tmvars b) ==> MEM x (ht_tyvars ty))`,
  REWRITE_TAC[ht_rhs;HT_CLOSED;GSYM ALL_MEM;GSYM HT_HAS_TYPE;CONJ_ASSOC]);;


let HT_TYVARS_SUBST = prove
 (`!ty a b. TYPE_SUBST a ty = TYPE_SUBST b ty <=>
    !x. MEM x (ht_tyvars ty) ==>
        TYPE_SUBST a (Tyvar x) = TYPE_SUBST b (Tyvar x)`,
  MATCH_MP_TAC type_INDUCT THEN
  REWRITE_TAC[ht_tyvars;MEM;MEM_APPEND;TYPE_SUBST;type_INJ] THEN
  REPEAT CONJ_TAC THEN REPEAT (GEN_TAC ORELSE DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let HT_RHS_VISIBLE = prove
 (`!ty rhs a b. ht_rhs ty rhs /\ TYPE_SUBST a ty = TYPE_SUBST b ty ==>
    !x. MEM x (ht_tmvars rhs) ==>
        TYPE_SUBST a (Tyvar x) = TYPE_SUBST b (Tyvar x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_RHS] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [HT_TYVARS_SUBST] THEN MESON_TAC[]);;

let ht_fresh = new_definition
 `ht_fresh env name <=>
    ~(name = "") /\ ~(name = "=") /\ ~(name = "@") /\
    ~(MEM name (MAP FST (env:(string#term)list)))`;;

let ht_context = new_recursive_definition list_RECURSION
 `(ht_context [] <=> T) /\
  (ht_context (CONS p env) <=>
     ht_fresh env (FST p) /\ ht_rhs (typeof(SND p)) (SND p) /\ ht_context env)`;;

let ht_define = new_definition
 `ht_define env name tm =
    ht_bind (ht_dest_eq tm) (\(l,r).
    ht_bind (ht_var l) (\(s,ty).
      if s = name /\ ht_fresh env name /\ ht_rhs ty r then SOME r else NONE))`;;

let HT_DEFINE = prove
 (`!env name tm r. ht_define env name tm = SOME r <=>
      ?ty. tm = (Var name ty === r) /\ ht_fresh env name /\ ht_rhs ty r`,
  REWRITE_TAC[ht_define;HT_BIND;HT_DEST_EQ;HT_VAR;EXISTS_PAIR_THM;
              HT_OPTION_GUARD;option_INJ] THEN MESON_TAC[]);;


let HT_DEFINE_EXTEND = prove
 (`!env name tm r. ht_context env /\ ht_define env name tm = SOME r ==>
    ht_context (CONS (name,r) env) /\ ([] |- r === r)`,
  REWRITE_TAC[HT_DEFINE;ht_context;ht_rhs;HT_WT] THEN
  MESON_TAC[CONJUNCT1 prove_RULES]);;

let ht_origin = new_recursive_definition list_RECURSION
 `(ht_origin [] (name:string) = NONE:term option) /\
  (ht_origin (CONS p env) name =
    if FST p = name then SOME(SND p) else ht_origin env name)`;;

let HT_ORIGIN = prove
 (`!env name r. ht_context env /\ ht_origin env name = SOME r ==>
     ht_rhs (typeof r) r /\ MEM name (MAP FST env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_context;ht_origin;option_DISTINCT;MAP;MEM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ] THEN
  ASM_MESON_TAC[]);;

let HT_ORIGIN_PRESERVED = prove
 (`!env name tm r old b.
    ht_context env /\ ht_define env name tm = SOME r /\ ht_origin env old = SOME b ==>
    ht_origin (CONS (name,r) env) old = SOME b`,
  REWRITE_TAC[HT_DEFINE;ht_fresh;ht_origin] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[HT_ORIGIN]);;

let ht_bindings = new_recursive_definition type_RECURSION
 `(ht_bindings (Tyvar x) ty = [(ty,Tyvar x)]) /\
  (ht_bindings Bool ty = []) /\ (ht_bindings Ind ty = []) /\
  (ht_bindings (Fun a b) ty =
    APPEND (ht_bindings a (domain ty)) (ht_bindings b (codomain ty)))`;;

let ht_instance = new_definition
 `ht_instance rhs ty =
    let sub = ht_bindings (typeof rhs) ty in
    if TYPE_SUBST sub (typeof rhs) = ty then
      let b = INST sub rhs in
      if ht_rhs ty b then SOME b else NONE
    else NONE`;;

let HT_INSTANCE = prove
 (`!rhs ty b. ht_instance rhs ty = SOME b ==>
    ht_rhs ty b /\ ?sub. TYPE_SUBST sub (typeof rhs) = ty /\ b = INST sub rhs`,
  REWRITE_TAC[ht_instance;LET_DEF;LET_END_DEF;HT_OPTION_GUARD;option_INJ] THEN
  MESON_TAC[]);;


let HT_BINDINGS = prove
 (`!pat sub y t. MEM (t,y) (ht_bindings pat (TYPE_SUBST sub pat)) <=>
      ?x. MEM x (ht_tyvars pat) /\ y = Tyvar x /\ t = TYPE_SUBST sub (Tyvar x)`,
  MATCH_MP_TAC type_INDUCT THEN
  REWRITE_TAC[ht_bindings;ht_tyvars;TYPE_SUBST;domain;codomain;MEM_APPEND;MEM;PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN REPEAT (GEN_TAC ORELSE DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let HT_ASSOC_UNIQUE = prove
 (`!xs (a:A) (b:B) d.
    MEM (b,a) xs /\ (!t. MEM (t,a) xs ==> t = b) ==> REV_ASSOCD a xs d = b`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[MEM;FORALL_PAIR_THM;PAIR_EQ;REV_ASSOCD] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let HT_BINDINGS_COMPLETE = prove
 (`!pat sub. TYPE_SUBST (ht_bindings pat (TYPE_SUBST sub pat)) pat = TYPE_SUBST sub pat`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [HT_TYVARS_SUBST] THEN
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [TYPE_SUBST] THEN
  MATCH_MP_TAC HT_ASSOC_UNIQUE THEN REWRITE_TAC[HT_BINDINGS;type_INJ] THEN
  ASM_MESON_TAC[]);;

let HT_TYPE_INSTANCE = prove
 (`!pat ty. TYPE_SUBST (ht_bindings pat ty) pat = ty <=>
           ?sub. TYPE_SUBST sub pat = ty`,
  MESON_TAC[HT_BINDINGS_COMPLETE]);;


let ht_decl = new_recursive_definition list_RECURSION
 `(ht_decl env tms [] = NONE) /\
  (ht_decl env tms (CONS tag args) =
    if tag = 67 then
      ht_bind (ht_read_index (LENGTH tms) args) (\q.
      ht_bind (ht_symbol (SND q)) (\name.
      ht_bind (ht_define env name (EL (FST q) tms)) (\b.
        SOME (name,b))))
    else NONE)`;;

let HT_DECL = prove
 (`!env tms line name b. ht_decl env tms line = SOME(name,b) <=>
     ?args i. line = CONS 67 args /\ ht_index (LENGTH tms) args i (ht_text name) /\
              ~(name = "") /\ ht_define env name (EL i tms) = SOME b`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_decl;NOT_CONS_NIL;HT_OPTION_GUARD;HT_BIND;HT_SYMBOL;
      HT_READ_INDEX;EXISTS_PAIR_THM;option_DISTINCT;option_INJ;PAIR_EQ;CONS_11] THEN
  MESON_TAC[]);;

let HT_DECL_EXTEND = prove
 (`!env tms line p. ht_context env /\ ht_decl env tms line = SOME p ==>
     ht_context (CONS p env) /\ ([] |- SND p === SND p)`,
  REWRITE_TAC[FORALL_PAIR_THM;HT_DECL] THEN MESON_TAC[HT_DEFINE_EXTEND]);;

let ht_unfold = new_recursive_definition list_RECURSION
 `(ht_unfold env tys [] = NONE) /\
  (ht_unfold env tys (CONS tag args) =
    if tag = 99 then
      ht_bind (ht_read_index (LENGTH tys) args) (\q.
      ht_bind (ht_symbol (SND q)) (\name.
      ht_bind (ht_origin env name) (\rhs.
        ht_instance rhs (EL (FST q) tys))))
    else NONE)`;;

let HT_UNFOLD = prove
 (`!env tys line b. ht_unfold env tys line = SOME b ==>
     ?args i name rhs sub.
       line = CONS 99 args /\ ht_index (LENGTH tys) args i (ht_text name) /\
       ht_origin env name = SOME rhs /\
       TYPE_SUBST sub (typeof rhs) = EL i tys /\ b = INST sub rhs /\
       ht_rhs (EL i tys) b`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_unfold;HT_OPTION_GUARD;HT_BIND;HT_SYMBOL;
              HT_READ_INDEX;EXISTS_PAIR_THM;option_DISTINCT;CONS_11] THEN
  MESON_TAC[HT_INSTANCE]);;


let ht_try = new_recursive_definition option_RECURSION
 `(ht_try NONE (alt:A option) = alt) /\
  (ht_try (SOME x) alt = SOME x)`;;

let ht_ctxterm = new_definition
 `ht_ctxterm env tys tms line =
     ht_try (ht_read_tmline tys tms line) (ht_unfold env tys line)`;;

let HT_CTXTERM = prove
 (`!env tys tms line b. ht_ctxterm env tys tms line = SOME b ==> welltyped b`,
  REWRITE_TAC[ht_ctxterm] THEN
  SUBGOAL_THEN `!x y (b:term). ht_try x y = SOME b ==> x = SOME b \/ y = SOME b`
    ASSUME_TAC THENL
   [MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[ht_try] THEN MESON_TAC[];
    ASM_MESON_TAC[HT_READ_TMLINE;HT_TMLINE_TYPED;HT_UNFOLD;HT_RHS;welltyped]]);;

(* Only a pending definition may be superseded without a t line.
   Its expansion enters the context immediately. The optional theorem
   checks as reflexivity on the unfolded right hand side. *)
let ht_ctxreader = new_recursive_definition list_RECURSION
 `(ht_ctxreader [] env tys tms n names pending drop =
      if pending = NONE then SOME (env,[]) else NONE) /\
  (ht_ctxreader (CONS line lines) env tys tms n names pending drop =
      if line = [] then NONE
      else if ht_kind line = 1 then
        ht_bind (ht_read_tyline tys line)
          (\ty. ht_ctxreader lines env (CONS ty tys) tms n names pending drop)
      else if ht_kind line = 2 then
        ht_bind (ht_ctxterm env tys tms line)
          (\tm. ht_ctxreader lines env tys (CONS tm tms) n names pending drop)
      else if ht_kind line = 3 then
        ht_bind pending
          (\r. ht_bind (ht_read_claim tms line)
            (\hp. ht_bind (ht_ctxreader lines env tys tms (SUC n) names NONE F)
              (\p. SOME(FST p,CONS (r,hp) (SND p)))))
      else if ht_kind line = 4 then
        ht_bind (ht_read_name n names line)
          (\name. ht_ctxreader lines env tys tms n (CONS name names) pending drop)
      else if pending = NONE \/ drop then
        if HD line = 67 then
          ht_bind (ht_decl env tms line)
            (\defn. ht_ctxreader lines (CONS defn env) tys tms n names
                           (SOME (HRefl (SND defn))) T)
        else ht_bind (ht_read_inference tys tms n line)
          (\r. ht_ctxreader lines env tys tms n names (SOME r) F)
      else NONE)`;;

let HT_CTXREADER = prove
 (`!lines env tys tms n names pending drop env' ins.
     ht_context env /\
     ht_ctxreader lines env tys tms n names pending drop = SOME(env',ins)
     ==> ht_context env'`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_ctxreader] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[HT_BIND;EXISTS_PAIR_THM;option_DISTINCT;
                                          option_INJ;PAIR_EQ] THEN
  ASM_MESON_TAC[HT_DECL_EXTEND]);;

let ht_expand = new_definition
 `ht_expand bs =
    ht_bind (ht_read_lines bs) (\lines.
    ht_bind (ht_ctxreader lines [] [] [] 0 [] NONE F) (\(env,ins).
    ht_bind (ht_replay ins []) (\hp. SOME(env,hp))))`;;

let HT_EXPAND_SOUND = prove
 (`!bs env h p. ht_expand bs = SOME(env,h,p) ==> ht_context env /\ (h |- p)`,
  REWRITE_TAC[ht_expand;HT_BIND;EXISTS_PAIR_THM;option_INJ;PAIR_EQ;HT_REPLAY_EXACT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[HT_CTXREADER;ht_context;HT_SOUND]);;

