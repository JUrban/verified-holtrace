(* Specialize the equations to first-order procedures. Higher-order
   arguments are static. Their free data become ordinary arguments.
   The compiler will have to prove a procedure theorem for each body,
   including the specializations of recursive higher-order operations. *)
needs "../../proof/rq_equations.ml";;
needs "../../proof/reader_tree.ml";;

let rec rq_encode ty =
  match dest_type ty with
  | "num",_ -> `RQAtom`
  | "bool",_ -> `rq_bool`
  | "char",_ -> `rq_char`
  | "type",_ -> `rq_type`
  | "term",_ -> `rq_term`
  | "ht_local_ref",_ -> `rq_ref`
  | "ht_local",_ -> `rq_local`
  | "ht_entry",_ -> `rq_entry`
  | "ht_rule",_ -> `rq_rule`
  | "ht_request",_ -> `rq_request`
  | "ht_branch",[a] -> list_mk_icomb "rq_branch" [rq_encode a]
  | "list",[a] -> list_mk_icomb "rq_list" [rq_encode a]
  | "option",[a] -> list_mk_icomb "rq_option" [rq_encode a]
  | "prod",[a;b] -> list_mk_icomb "rq_prod" [rq_encode a;rq_encode b]
  | _ -> failwith ("unsupported request type: "^string_of_type ty);;

let rq_repr tm = mk_comb(rq_encode (type_of tm),tm);;

let rec rq_injective_ty ty =
  match dest_type ty with
  | "num",_ -> RQ_ATOM_EQ
  | "bool",_ -> RQ_BOOL_EQ
  | "char",_ -> RQ_CHAR_EQ
  | "type",_ -> RQ_TYPE_EQ
  | "term",_ -> RQ_TERM_EQ
  | "ht_local_ref",_ -> RQ_REF_EQ
  | "ht_local",_ -> RQ_LOCAL_EQ
  | "ht_entry",_ -> RQ_ENTRY_EQ
  | "ht_rule",_ -> RQ_RULE_EQ
  | "ht_request",_ -> RQ_REQUEST_EQ
  | "ht_branch",[a] -> rq_inj_mp RQ_BRANCH_EQ (rq_injective_ty a)
  | "list",[a] -> rq_inj_mp RQ_LIST_EQ (rq_injective_ty a)
  | "option",[a] -> rq_inj_mp RQ_OPTION_EQ (rq_injective_ty a)
  | "prod",[a;b] -> rq_inj_mp (rq_inj_mp RQ_PROD_EQ (rq_injective_ty a)) (rq_injective_ty b)
  | _ -> failwith ("comparison at "^string_of_type ty);;

let rq_constructor_names =
 ["T";"F";"NIL";"CONS";"NONE";"SOME";",";"ASCII";"Tyvar";"Bool";"Ind";"Fun";
  "Var";"Equal";"Select";"Comb";"Abs";"HBound";"HFree";"HLeaf";"HEq";"HSel";"HApp";"HLam";
  "HDefine";"HSubset";"HRefl";"HAssume";"HBeta";"HTrans";"HComb";"HAbs";"HEqmp";
  "HDeduct";"HInst";"HType";"HIdle";"HOrdinary";"HIntroduce";"HPostulate";"HSingle";"HJoin"];;

let rq_name tm = fst(dest_const(fst(strip_comb tm)));;

(* Eliminate a tuple binder by eta-expanding the actual pair. *)
let rec rq_tuple pattern t =
  if not (is_pair pattern) then REFL t else
  let l,r = dest_pair pattern in
  let th = SYM (ISPEC t PAIR) in
  let a,b = dest_pair(rhs(concl th)) in
  TRANS th (MK_COMB(AP_TERM (rator(rator(rhs(concl th)))) (rq_tuple l a),rq_tuple r b));;

let rq_beta tm =
  if is_abs(rator tm) then BETA_CONV tm else
  let pat = fst(dest_gabs(rator tm)) in
  let th = AP_TERM (rator tm) (rq_tuple pat (rand tm)) in
  TRANS th (GEN_BETA_CONV (rhs(concl th)));;

let rq_normalize =
  let multi tm =
    let f,args = strip_comb tm in
    if not (is_const f && fst(dest_const f) = "LET" && length args > 2)
    then failwith "not a simultaneous let"
    else funpow (length args - 2) RATOR_CONV (REWR_CONV LET_DEF) tm in
  let rule = FIRST_CONV [REWR_CONV ht_spec_step;REWR_CONV LET_END_DEF;
                         REWR_CONV o_THM;multi] in
  DEPTH_CONV (fun tm ->
    if is_comb tm && is_gabs(rator tm) then rq_beta tm else rule tm);;

(* Use fresh canonical parameter names for a specialized body. *)
let rq_specialize tm =
  let f,args = strip_comb tm in
  let fixed a = can dest_fun_ty (type_of a) in
  (* For a call f (ht_unblock a), specialize f to that view of the
     archive and pass a itself. Its procedure theorem must still return
     the result of f on the ordinary list. *)
  let blocked a = is_comb a && is_const (rator a) &&
                  fst(dest_const(rator a)) = "ht_unblock" in
  let captured = freesl (filter fixed args) in
  let actual = captured @ map (fun a -> if blocked a then rand a else a)
                              (filter (not o fixed) args) in
  let params = List.mapi (fun n x -> mk_var("rqv"^string_of_int n,type_of x)) actual in
  let cp,rest = chop_list (length captured) params in
  let rec apply vs = function
    | [] -> []
    | a::t when fixed a -> vsubst (zip cp captured) a :: apply vs t
    | a::t when blocked a -> mk_comb(rator a,hd vs) :: apply (tl vs) t
    | _::t -> hd vs :: apply (tl vs) t in
  (list_mk_comb(f,apply rest args),params),actual;;

type rq_view =
  Rqvariable
| Rqconstructor of term list
| Rqprim of int * term list
| Rqif of term * term * term
| Rqcall of (term * term list) * term list
| Rqrewrite of thm;;

let rq_view tm =
  if is_var tm then Rqvariable
  else if is_numeral tm || can dest_char tm then Rqconstructor []
  else let f,args = strip_comb tm in
  if not(is_const f) then failwith ("unreduced application "^string_of_term tm) else
  let name = fst(dest_const f) in
  if mem name rq_constructor_names then Rqconstructor args else
  match name,args with
  | "COND",[p;a;b] -> Rqif(p,a,b)
  | "+",_ -> Rqprim(9,args)
  | "-",_ -> Rqprim(10,args)
  | "<",[m;n] when n = `2 EXP 64` -> Rqprim(14,[m])
  | "<",_ -> Rqprim(11,args)
  | "=",_ -> Rqprim(12,args)
  | "*",[x;y] when x = `32` -> Rqprim(13,[y])
  | "ht_char",_ -> Rqprim(15,args)
  | "ht_ascii",_ -> Rqprim(0,args)
  | "/\\",_ | "\\/",_ | "==>",_ | "~",_ | "<=",_ | "SUC",_ ->
       Rqrewrite(FIRST_CONV (map REWR_CONV RQ_SHORTCUTS) tm)
  | _ -> let key,xs = rq_specialize tm in Rqcall(key,xs);;

(* Source equations can be partial. For example domain is specified on
   function types. Missing patterns must compile to a rejecting edge. *)
type rq_tree =
  Rqfail
| Rqbody of thm
| Rqcases of term * (term * rq_tree) list;;

let rq_constructors ty =
  let n,_ = dest_type ty in
  let y = genvar ty in
  let th = ISPEC y (cases n) in
  map (fun d ->
    let vs,b = strip_exists d in
    vsubst (map (fun v -> genvar(type_of v),v) vs) (rhs b))
    (disjuncts(concl th));;

let rq_split_pattern pat tm =
  let rec compare p t =
    if is_var p || aconv p t || (is_const p && is_const t && fst(dest_const p) = fst(dest_const t)) then []
    else if is_var t then [t]
    else if is_comb p && is_comb t then compare (rator p) (rator t) @ compare (rand p) (rand t)
    else failwith "incompatible pattern" in
  hd (compare pat tm);;

let rq_equation_tree ruleset tm =
  let rules = filter (fun th -> rq_name(lhs(concl th)) = rq_name tm) ruleset in
  if rules = [] then failwith ("no defining equations for "^string_of_term tm) else
  let rec tree t =
    match tryfind (fun th -> Some(REWR_CONV th t)) rules with
    | Some th -> Rqbody (CONV_RULE (RAND_CONV rq_normalize) th)
    | None -> failwith "empty equation"
    | exception Failure _ ->
      (match tryfind (fun th -> rq_split_pattern (lhs(concl th)) t) rules with
       | v ->
         let branch p = p,tree (vsubst [p,v] t) in
         Rqcases(v,map branch (rq_constructors(type_of v)))
       | exception Failure _ -> Rqfail) in
  tree tm;;

let rq_discover_with ruleset entry =
  let todo = Queue.create() and seen = Hashtbl.create 1000 in
  let add key = if not(Hashtbl.mem seen key) then
    (Hashtbl.add seen key ();Queue.add key todo) in
  let rec visit tm =
    ignore (rq_encode(type_of tm));
    match rq_view tm with
    | Rqvariable -> ()
    | Rqconstructor xs | Rqprim(_,xs) -> do_list visit xs
    | Rqif(p,a,b) -> do_list visit [p;a;b]
    | Rqcall(key,args) -> add key;do_list visit args
    | Rqrewrite th -> visit(rhs(concl th)) in
  let rec walk = function
    | Rqfail -> ()
    | Rqbody th -> visit(rhs(concl th))
    | Rqcases(_,cs) -> do_list (walk o snd) cs in
  let rec loop acc =
    if Queue.is_empty todo then rev acc else
    let tm,vs = Queue.take todo in
    if Hashtbl.length seen > 4000 then failwith "unbounded specialization";
    try let tree = rq_equation_tree ruleset tm in
        walk tree;
        loop (((tm,vs),tree)::acc)
    with Failure e ->
      if String.length e > 220 then failwith e
      else failwith (e^"\n  compiling "^string_of_term tm) in
  add (fst(rq_specialize entry));loop [];;

let rq_discover = rq_discover_with rq_source_rules;;
