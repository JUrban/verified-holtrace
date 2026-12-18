(* Constant declarations and nonempty subset types. An HSubset entry fixes
   the type operator, index, bijection symbols, parameters and predicate.
   The proof of a witness belongs to the introduction rule, not this data. *)
needs "../proof/type_stamp.ml";;
needs "../proof/opaque_read.ml";;

let ht_entry_INDUCT,ht_entry_RECURSION = define_type
 "ht_entry = HDefine string term
           | HSubset string num string string (string list) term";;

let ht_tyops = new_recursive_definition ht_entry_RECURSION
 `(ht_tyops (HDefine n t) = []:(string#num#num)list) /\
  (ht_tyops (HSubset name k a r vs p) = [(name,k,LENGTH vs)])`;;

let ht_schemes = new_recursive_definition ht_entry_RECURSION
 `(ht_schemes (HDefine n t) = [(n,typeof t)]) /\
  (ht_schemes (HSubset name k a r vs p) =
     [(a,Fun (domain (typeof p)) (ht_tyapp k (MAP Tyvar vs)));
      (r,Fun (ht_tyapp k (MAP Tyvar vs)) (domain (typeof p)))])`;;

let ht_operators = new_recursive_definition list_RECURSION
 `(ht_operators [] = [("ind",0,0)]) /\
  (ht_operators (CONS d ds) = APPEND (ht_tyops d) (ht_operators ds))`;;

let ht_symbols = new_recursive_definition list_RECURSION
 `(ht_symbols [] = []:(string#type)list) /\
  (ht_symbols (CONS d ds) = APPEND (ht_schemes d) (ht_symbols ds))`;;

let ht_arity = new_definition
 `ht_arity ds k n <=> MEM (k,n) (MAP SND (ht_operators ds))`;;

let ht_operator_fresh = new_definition
 `ht_operator_fresh ds name k <=>
    ~(name = "") /\ ~(name = "bool") /\ ~(name = "fun") /\
    ~MEM name (MAP FST (ht_operators ds)) /\
    ~MEM k (MAP (\d. FST (SND d)) (ht_operators ds))`;;

let ht_symbol_fresh = new_definition
 `ht_symbol_fresh ds name <=>
    ~(name = "") /\ ~(name = "=") /\ ~(name = "@") /\
    ~MEM name (MAP FST (ht_symbols ds))`;;

let ht_instance_of = new_definition
 `ht_instance_of pat ty <=>
    TYPE_SUBST (ht_bindings pat ty) pat = ty /\
    ALL (\p. ~(FST p = Ind)) (ht_bindings pat ty)`;;

let HT_INSTANCE_OF = prove
 (`!sigty pat ty. ht_type_ok sigty pat /\ ht_type_ok sigty ty ==>
   (ht_instance_of pat ty <=> ht_proper_instance sigty pat ty)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HT_TYPE_OK_SCHEME;ht_instance_of;GSYM ALL_MEM;FORALL_PAIR_THM] THEN
  MESON_TAC[]);;

let ht_symbol_instance = new_definition
 `ht_symbol_instance ds name ty <=>
    EX (\p. FST p = name /\ ht_instance_of (SND p) ty) (ht_symbols ds)`;;

let ht_in_language = new_recursive_definition term_RECURSION
 `(ht_in_language ds (Var s ty) <=>
     ht_type_ok (ht_arity ds) ty /\
     ((?x. s = ht_user x) \/ (?c. s = ht_const c /\ ht_symbol_instance ds c ty))) /\
  (ht_in_language ds (Equal ty) <=> ht_type_ok (ht_arity ds) ty) /\
  (ht_in_language ds (Select ty) <=> ht_type_ok (ht_arity ds) ty) /\
  (ht_in_language ds (Comb f x) <=> ht_in_language ds f /\ ht_in_language ds x) /\
  (ht_in_language ds (Abs s ty b) <=>
     ht_type_ok (ht_arity ds) ty /\ (?x. s = ht_user x) /\ ht_in_language ds b)`;;

let HT_LANGUAGE_TYPE = prove
 (`!ds t. ht_in_language ds t /\ ht_wt t ==> ht_type_ok (ht_arity ds) (typeof t)`,
  GEN_TAC THEN MATCH_MP_TAC term_INDUCT THEN
  REWRITE_TAC[ht_in_language;ht_wt;typeof] THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ht_type_ok_RULES] THEN
  ASM_MESON_TAC[HT_TYPE_OK_FUN]);;

let HT_LANGUAGE_APPLICATION = prove
 (`!ds f x k xs. ht_in_language ds (Comb f x) /\ ht_wt (Comb f x) ==>
                   ~(typeof f = ht_tyapp k xs)`,
  REWRITE_TAC[ht_in_language;ht_wt] THEN
  MESON_TAC[HT_LANGUAGE_TYPE;HT_TYAPP_NOT_FUN]);;

let ht_earlier = new_recursive_definition list_RECURSION
 `(ht_earlier [] ys <=> ~(ys = []:num list)) /\
  (ht_earlier (CONS x xs) ys <=>
    ~(ys = []) /\ (x < HD ys \/ (x = HD ys /\ ht_earlier xs (TL ys))))`;;

let ht_ordered_names = new_recursive_definition list_RECURSION
 `(ht_ordered_names [] <=> T) /\
  (ht_ordered_names (CONS x xs) <=>
     ALL (\y. ht_earlier (ht_text x) (ht_text y)) xs /\ ht_ordered_names xs)`;;

let ht_parameters = new_definition
 `ht_parameters vs p <=>
    ht_ordered_names vs /\
    ALL (\v. MEM v vs) (ht_tmvars p) /\ ALL (\v. MEM v (ht_tmvars p)) vs`;;

let ht_can_declare = new_recursive_definition ht_entry_RECURSION
 `(ht_can_declare ds (HDefine name rhs) <=>
     ht_symbol_fresh ds name /\ ht_in_language ds rhs /\ ht_wt rhs /\ ht_closed_rhs rhs /\
     ALL (\x. MEM x (ht_tyvars (typeof rhs))) (ht_tmvars rhs)) /\
  (ht_can_declare ds (HSubset name k a r vs p) <=>
     ht_operator_fresh ds name k /\ ht_symbol_fresh ds a /\ ht_symbol_fresh ds r /\
     ~(a = r) /\ ht_parameters vs p /\ ht_in_language ds p /\ ht_wt p /\
     ht_closed_rhs p /\ typeof p = Fun (domain (typeof p)) Bool /\
     ht_type_ok (ht_arity ds) (domain (typeof p)))`;;

let ht_signature = new_recursive_definition list_RECURSION
 `(ht_signature [] <=> T) /\
  (ht_signature (CONS d ds) <=> ht_signature ds /\ ht_can_declare ds d)`;;
