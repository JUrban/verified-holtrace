(* Native HOLTrace 1. In all four reference spaces index zero denotes
   the most recent slot. The proof checker validates the decoded objects
   before adding them to the live state. *)
needs "../proof/type_rules.ml";;

let ht_read_parameters = new_recursive_definition num_RECURSION
 `(ht_read_parameters tys 0 args = SOME([]:type list,args:num list)) /\
  (ht_read_parameters tys (SUC n) args =
     ht_bind (ht_read_index (LENGTH tys) args) (\q.
     ht_bind (ht_read_parameters tys n (SND q)) (\r.
       SOME(CONS (EL (FST q) tys) (FST r),SND r))))`;;

let ht_resolve_constructor = new_recursive_definition list_RECURSION
 `(ht_resolve_constructor [] name args = NONE) /\
  (ht_resolve_constructor (CONS d ds) name args =
     if name = FST d then
       if LENGTH args = SND(SND d) then SOME(ht_tyapp (FST(SND d)) args) else NONE
     else ht_resolve_constructor ds name args)`;;

let ht_full_type = new_definition
 `ht_full_type ds tys line =
    if line = [] then NONE
    else if HD line = 97 then ht_bind (ht_symbol (TL line)) (\s. SOME(Tyvar s))
    else if HD line = 98 then
      ht_bind (ht_read_mag (TL line)) (\q.
      if FST q <= LENGTH (SND q) then
        ht_bind (ht_read_parameters tys (FST q) (SND q)) (\r.
        ht_bind (ht_symbol (SND r)) (\name.
          if name = "bool" /\ FST r = [] then SOME Bool
          else if name = "fun" /\ LENGTH(FST r) = 2
          then SOME(Fun (HD(FST r)) (HD(TL(FST r))))
          else ht_resolve_constructor (ht_operators ds) name (FST r)))
      else NONE)
    else NONE`;;

let ht_full_node = new_definition
 `ht_full_node tms tag ty rest =
    if tag = 100 then ht_bind (ht_symbol rest) (\s. SOME(Var (ht_user s) ty))
    else if tag = 99 /\ ~(rest = [61]) /\ ~(rest = [64])
         then ht_bind (ht_symbol rest) (\s. SOME(Var (ht_const s) ty))
    else ht_typed_node tms tag ty rest`;;

let ht_full_term = new_recursive_definition list_RECURSION
 `(ht_full_term tys tms [] = NONE) /\
  (ht_full_term tys tms (CONS tag args) =
     ht_bind (ht_read_index (LENGTH tys) args) (\q.
     ht_bind (ht_full_node tms tag (EL (FST q) tys) (SND q)) (\t.
       if typeof t = EL (FST q) tys then SOME t else NONE)))`;;

let ht_brackets = new_recursive_definition list_RECURSION
 `(ht_brackets [] = [[]:num list]) /\
  (ht_brackets (CONS c cs) =
    if c = 93 then CONS [] (ht_brackets cs)
    else CONS (CONS c (HD (ht_brackets cs))) (TL (ht_brackets cs)))`;;

let ht_descriptor = new_definition
 `ht_descriptor xs =
    let fields = ht_brackets xs in
    if 5 <= LENGTH fields /\ HD fields = [] /\ LAST fields = [] /\
       ALL (\s. ~(s = [])) (TL (BUTLAST fields))
    then SOME (MAP (MAP ht_char) (TL (BUTLAST fields))) else NONE`;;

let ht_subset_entry = new_recursive_definition ht_entry_RECURSION
 `(ht_subset_entry (HDefine n t) <=> F) /\
  (ht_subset_entry (HSubset name k a r vs p) <=> T)`;;

let ht_new_index = new_definition
 `ht_new_index ds name =
    if name = "prod" then 1 else if name = "num" then 2
    else 3 + LENGTH (FILTER ht_subset_entry ds)`;;

let ht_full_define = new_definition
 `ht_full_define tms args =
    ht_bind (ht_read_index (LENGTH tms) args) (\q.
    ht_bind (ht_symbol (SND q)) (\name.
    ht_bind (ht_dest_eq (EL (FST q) tms)) (\(l,r).
      if l = Var (ht_user name) (typeof r) then SOME(HDefine name r) else NONE)))`;;

let ht_full_subset = new_definition
 `ht_full_subset ds tys tms count args =
    ht_bind (ht_read_index (LENGTH tys) args) (\u.
    ht_bind (ht_read_index (LENGTH tms) (SND u)) (\v.
    ht_bind (ht_read_index count (SND v)) (\q.
    ht_bind (ht_descriptor (SND q)) (\names.
      let p = EL (FST v) tms in
      if typeof p = Fun (EL (FST u) tys) Bool
      then SOME(HSubset (HD names) (ht_new_index ds (HD names))
                 (HD(TL names)) (HD(TL(TL names))) (TL(TL(TL names))) p,FST q)
      else NONE))))`;;

let ht_full_companion = new_definition
 `ht_full_companion ds args =
    let defs = FILTER ht_subset_entry ds in
    ht_bind (ht_read_index (LENGTH defs) args) (\q.
      if SND q = [] then SOME(EL (FST q) defs) else NONE)`;;

let ht_full_axiom = new_definition
 `ht_full_axiom (tms:term list) args =
    ht_bind (ht_read_index (LENGTH tms) args) (\q.
      if SND q = [] then SOME(EL (FST q) tms) else NONE)`;;
