(* Keep the surface syntax of definitions and claims. Encode user
   variables and defined constants in disjoint namespaces, retaining
   primitive equality and choice as Model constructors. *)
needs "../proof/context.ml";;

let ht_user = new_definition `ht_user name = CONS (HD "v") name`;;
let ht_const = new_definition `ht_const name = CONS (HD "c") name`;;

let HT_NAMESPACES = prove
 (`(!s t. ~(ht_user s = ht_const t)) /\
   (!s t. ht_user s = ht_user t <=> s = t) /\
   (!s t. ht_const s = ht_const t <=> s = t)`,
  REWRITE_TAC[ht_user;ht_const;CONS_11;HD] THEN
  CONV_TAC (DEPTH_CONV CHAR_EQ_CONV) THEN REWRITE_TAC[]);;

let ht_flatten_ctx = new_definition
 `ht_flatten_ctx defs = MAP (\p:string#term#term. (FST p,SND(SND p))) defs`;;

let ht_denote = new_definition
 `ht_denote env s ty = ht_bind (ht_origin env s) (\r. ht_instance r ty)`;;

let ht_erase = new_recursive_definition term_RECURSION
 `(ht_erase env (Var s ty) =
     if s = "" then NONE
     else if HD s = HD "v" then SOME(Var (TL s) ty)
     else if HD s = HD "c" then ht_denote env (TL s) ty else NONE) /\
  (ht_erase env (Equal ty) = SOME(Equal ty)) /\
  (ht_erase env (Select ty) = SOME(Select ty)) /\
  (ht_erase env (Comb f x) =
     ht_bind (ht_erase env f) (\g.
     ht_bind (ht_erase env x) (\y. SOME(Comb g y)))) /\
  (ht_erase env (Abs s ty b) =
     if ~(s = "") /\ HD s = HD "v" then
       ht_bind (ht_erase env b) (\c. SOME(Abs (TL s) ty c))
     else NONE)`;;

let HT_ERASE_USER = prove
 (`!env s ty. ht_erase env (Var (ht_user s) ty) = SOME(Var s ty)`,
  REWRITE_TAC[ht_erase;ht_user;NOT_CONS_NIL;HD;TL]);;

let HT_ERASE_CONST = prove
 (`!env s ty. ht_erase env (Var (ht_const s) ty) = ht_denote env s ty`,
  REWRITE_TAC[ht_erase;ht_const;NOT_CONS_NIL;HD;TL] THEN
  CONV_TAC (DEPTH_CONV CHAR_EQ_CONV) THEN REWRITE_TAC[]);;

let HT_DENOTE_PRESERVED = prove
 (`!env name tm r old ty b.
    ht_context env /\ ht_define env name tm = SOME r /\ ht_denote env old ty = SOME b ==>
    ht_denote (CONS (name,r) env) old ty = SOME b`,
  REWRITE_TAC[ht_denote;HT_BIND] THEN MESON_TAC[HT_ORIGIN_PRESERVED]);;


let HT_ERASE_PRESERVED = prove
 (`!env name tm r.
    ht_context env /\ ht_define env name tm = SOME r ==>
    !t b. ht_erase env t = SOME b ==>
    ht_erase (CONS (name,r) env) t = SOME b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[ht_erase] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[HT_BIND;option_INJ;option_DISTINCT] THEN
  ASM_MESON_TAC[HT_DENOTE_PRESERVED]);;

let HT_DENOTE_TYPE = prove
 (`!env s ty b. ht_denote env s ty = SOME b ==> ht_wt b /\ typeof b = ty`,
  REWRITE_TAC[ht_denote;HT_BIND] THEN MESON_TAC[HT_INSTANCE;ht_rhs]);;

let HT_ERASE_TYPE = prove
 (`!t env b. ht_wt t /\ ht_erase env t = SOME b ==>
     ht_wt b /\ typeof b = typeof t`,
  MATCH_MP_TAC term_INDUCT THEN REWRITE_TAC[ht_erase;ht_wt;typeof] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;option_DISTINCT;option_INJ] THEN
  REPEAT STRIP_TAC THEN
  TRY(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  REWRITE_TAC[ht_wt;typeof] THEN ASM_MESON_TAC[HT_DENOTE_TYPE]);;


let ht_definition = new_definition
 `ht_definition defs name rhs body <=>
    ht_wt rhs /\ ALL (\x. MEM x (ht_tyvars (typeof rhs))) (ht_tmvars rhs) /\
    ht_erase (ht_flatten_ctx defs) rhs = SOME body /\
    ht_define (ht_flatten_ctx defs) name (Var name (typeof rhs) === body) = SOME body`;;

let ht_named_context = new_recursive_definition list_RECURSION
 `(ht_named_context [] <=> T) /\
  (ht_named_context (CONS p defs) <=>
     ht_definition defs (FST p) (FST(SND p)) (SND(SND p)) /\ ht_named_context defs)`;;

let HT_NAMED_CONTEXT = prove
 (`!defs. ht_named_context defs ==> ht_context (ht_flatten_ctx defs)`,
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_named_context;ht_definition;ht_flatten_ctx;MAP] THEN
  MESON_TAC[HT_DEFINE_EXTEND;ht_context]);;

let HT_NAMED_STABLE = prove
 (`!defs name rhs body.
    ht_named_context defs /\ MEM (name,rhs,body) defs ==>
    ht_erase (ht_flatten_ctx defs) rhs = SOME body /\
    ht_origin (ht_flatten_ctx defs) name = SOME body`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[MEM;FORALL_PAIR_THM;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_named_context;ht_definition] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_flatten_ctx;MAP] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_flatten_ctx]) THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP (REWRITE_RULE[ht_flatten_ctx] HT_NAMED_CONTEXT)) THENL
   [ASM_MESON_TAC[HT_ERASE_PRESERVED];ASM_REWRITE_TAC[ht_origin];
    ASM_MESON_TAC[HT_ERASE_PRESERVED];ASM_MESON_TAC[HT_ORIGIN_PRESERVED]]);;


let ht_named_decl = new_recursive_definition list_RECURSION
 `(ht_named_decl defs tms [] = NONE) /\
  (ht_named_decl defs tms (CONS tag args) =
    if tag = 67 then
      ht_bind (ht_read_index (LENGTH tms) args) (\q.
      ht_bind (ht_symbol (SND q)) (\name.
      ht_bind (ht_dest_eq (EL (FST q) tms)) (\(l,r).
      ht_bind (ht_erase (ht_flatten_ctx defs) r) (\b.
        if l = Var (ht_user name) (typeof r) /\ ht_definition defs name r b
        then SOME (name,r,b) else NONE))))
    else NONE)`;;

let HT_NAMED_DECL = prove
 (`!defs tms line p.
    ht_named_context defs /\ ht_named_decl defs tms line = SOME p ==>
    ht_named_context (CONS p defs)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_named_decl;HT_OPTION_GUARD;HT_BIND;EXISTS_PAIR_THM;
              option_DISTINCT;option_INJ;ht_named_context] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM o check (is_var o rhs o concl)) THEN ASM_REWRITE_TAC[]);;

let ht_surface = new_definition
 `ht_surface env tms tag ty rest =
    if tag = 100 then ht_bind (ht_symbol rest) (\s. SOME(Var (ht_user s) ty))
    else ht_try (ht_typed_node tms tag ty rest)
      (if tag = 99 then
         ht_bind (ht_symbol rest) (\s.
         ht_bind (ht_denote env s ty) (\b. SOME(Var (ht_const s) ty)))
       else NONE)`;;

let ht_named_term = new_recursive_definition list_RECURSION
 `(ht_named_term env tys tms [] = NONE) /\
  (ht_named_term env tys tms (CONS tag args) =
     ht_bind (ht_read_index (LENGTH tys) args) (\p.
     ht_bind (ht_surface env tms tag (EL (FST p) tys) (SND p)) (\t.
     ht_bind (ht_erase env t) (\b.
       if ht_wt t /\ typeof t = EL (FST p) tys then SOME t else NONE))))`;;

let HT_NAMED_TERM = prove
 (`!env tys tms line t. ht_named_term env tys tms line = SOME t ==>
    ht_wt t /\ ?b. ht_erase env t = SOME b /\ ht_wt b /\ typeof b = typeof t`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_named_term;HT_BIND;HT_OPTION_GUARD;option_DISTINCT;option_INJ] THEN
  MESON_TAC[HT_ERASE_TYPE]);;

let ht_user_var = new_definition
 `ht_user_var t <=>
    ht_bind (ht_var t) (\p. SOME(~(FST p = "") /\ HD(FST p) = HD "v")) = SOME T`;;

let ht_named_permitted = new_recursive_definition ht_rule_RECURSION
 `(ht_named_permitted (HRefl t) <=> T) /\
  (ht_named_permitted (HAssume t) <=> T) /\
  (ht_named_permitted (HBeta t) <=> T) /\
  (ht_named_permitted (HTrans i j) <=> T) /\
  (ht_named_permitted (HComb i j) <=> T) /\
  (ht_named_permitted (HAbs t i) <=> ht_user_var t) /\
  (ht_named_permitted (HEqmp i j) <=> T) /\
  (ht_named_permitted (HDeduct i j) <=> T) /\
  (ht_named_permitted (HInst i sub) <=> ALL (\p. ht_user_var (SND p)) sub) /\
  (ht_named_permitted (HType i tys) <=> T)`;;

let HT_CONST_RIGID = prove
 (`!s ty. ~ht_user_var(Var (ht_const s) ty)`,
  REWRITE_TAC[ht_user_var;ht_var;ht_const;ht_bind;NOT_CONS_NIL;option_INJ;HD] THEN
  CONV_TAC (DEPTH_CONV CHAR_EQ_CONV) THEN REWRITE_TAC[]);;


let ht_defclaim = new_definition
 `ht_defclaim (p:string#term#term) =
     ([]:term list,Var (ht_const(FST p)) (typeof(FST(SND p))) === FST(SND p))`;;

let ht_named_reader = new_recursive_definition list_RECURSION
 `(ht_named_reader [] defs tys tms db names pending drop =
     if pending = NONE then ht_bind (ht_lookup db 0) (\hp. SOME(defs,hp)) else NONE) /\
  (ht_named_reader (CONS line lines) defs tys tms db names pending drop =
     if line = [] then NONE
     else if ht_kind line = 1 then
       ht_bind (ht_read_tyline tys line)
        (\ty. ht_named_reader lines defs (CONS ty tys) tms db names pending drop)
     else if ht_kind line = 2 then
       ht_bind (ht_named_term (ht_flatten_ctx defs) tys tms line)
        (\tm. ht_named_reader lines defs tys (CONS tm tms) db names pending drop)
     else if ht_kind line = 3 then
       ht_bind (ht_read_claim tms line)
        (\hp. if pending = SOME hp then
                ht_named_reader lines defs tys tms (CONS hp db) names NONE F
              else NONE)
     else if ht_kind line = 4 then
       ht_bind (ht_read_name (LENGTH db) names line)
        (\name. ht_named_reader lines defs tys tms db (CONS name names) pending drop)
     else if pending = NONE \/ drop then
       if HD line = 67 then
         ht_bind (ht_named_decl defs tms line)
          (\p. ht_named_reader lines (CONS p defs) tys tms db names (SOME(ht_defclaim p)) T)
       else ht_bind (ht_read_inference tys tms (LENGTH db) line)
          (\r. if ht_named_permitted r then ht_bind (ht_eval r db)
                 (\hp. ht_named_reader lines defs tys tms db names (SOME hp) F)
               else NONE)
     else NONE)`;;

let HT_NAMED_READER = prove
 (`!lines defs tys tms db names pending drop defs' hp.
     ht_named_context defs /\
     ht_named_reader lines defs tys tms db names pending drop = SOME(defs',hp)
     ==> ht_named_context defs'`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_named_reader] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;option_DISTINCT;
                                         option_INJ;PAIR_EQ] THEN
  ASM_MESON_TAC[HT_NAMED_DECL]);;

let ht_erase_list = new_recursive_definition list_RECURSION
 `(ht_erase_list env [] = SOME []) /\
  (ht_erase_list env (CONS h t) =
     ht_bind (ht_erase env h) (\x.
     ht_bind (ht_erase_list env t) (\xs. SOME(CONS x xs))))`;;

let ht_named = new_definition
 `ht_named bs =
    ht_bind (ht_read_lines bs) (\lines.
    ht_bind (ht_named_reader lines [] [] [] [] [] NONE F) (\(defs,h,p).
    ht_bind (ht_erase_list (ht_flatten_ctx defs) h) (\hs.
    ht_bind (ht_erase (ht_flatten_ctx defs) p) (\q.
      if ht_expand bs = SOME(ht_flatten_ctx defs,hs,q)
      then SOME(defs,h,p) else NONE))))`;;

let HT_NAMED_SOUND = prove
 (`!bs defs h p. ht_named bs = SOME(defs,h,p) ==>
    ht_named_context defs /\ ht_context (ht_flatten_ctx defs) /\
    ?hs q. ht_erase_list (ht_flatten_ctx defs) h = SOME hs /\
           ht_erase (ht_flatten_ctx defs) p = SOME q /\ (hs |- q)`,
  REWRITE_TAC[ht_named;HT_BIND;HT_OPTION_GUARD;option_INJ;PAIR_EQ;EXISTS_PAIR_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[HT_NAMED_READER;ht_named_context;HT_EXPAND_SOUND]);;


let ht_named_goal = new_definition
 `ht_named_goal bs defs p <=> ht_named bs = SOME(defs,[],p)`;;

let HT_NAMED_GOAL = prove
 (`!bs defs p. ht_named_goal bs defs p ==>
     ht_named_context defs /\
     ?q. ht_erase (ht_flatten_ctx defs) p = SOME q /\ ([] |- q)`,
  REWRITE_TAC[ht_named_goal] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP HT_NAMED_SOUND) THEN
  REWRITE_TAC[ht_erase_list;option_INJ] THEN MESON_TAC[]);;
