(* Independent target and defining equations. Read only the host HOL
   library. In particular neither the producer nor the linker supplies
   a formula. This pins a signature, not witnesses of nonemptiness. *)
needs "../proof/type_eval.ml";;

let rec ht_flt_type ty =
  if is_vartype ty then mk_comb(`Tyvar`,mk_string(dest_vartype ty)) else
  match dest_type ty with
  | "bool",[] -> `Bool`
  | "fun",[a;b] -> list_mk_comb(`Fun`,[ht_flt_type a;ht_flt_type b])
  | "ind",[] -> `ht_tyapp 0 []`
  | "prod",[a;b] ->
      mk_comb(`ht_tyapp 1`,mk_list([ht_flt_type a;ht_flt_type b],`:type`))
  | "num",[] -> `ht_tyapp 2 []`
  | name,_ -> failwith ("unexpected type in FLT specification: "^name);;

let rec ht_flt_term tm =
  if is_var tm then
    let x,ty = dest_var tm in list_mk_comb(`Var`,[mk_string ("v"^x);ht_flt_type ty])
  else if is_const tm then
    match dest_const tm with
    | "=",ty -> mk_comb(`Equal`,ht_flt_type (fst(dest_fun_ty ty)))
    | "@",ty -> mk_comb(`Select`,ht_flt_type (snd(dest_fun_ty ty)))
    | x,ty -> list_mk_comb(`Var`,[mk_string ("c"^x);ht_flt_type ty])
  else if is_comb tm then
    let f,a = dest_comb tm in list_mk_comb(`Comb`,[ht_flt_term f;ht_flt_term a])
  else let v,b = dest_abs tm in
    let x,ty = dest_var v in
    list_mk_comb(`Abs`,[mk_string ("v"^x);ht_flt_type ty;ht_flt_term b]);;

let ht_flt_goal = new_definition
 (let tm = `!(n:num) (x:num) (y:num) (z:num).
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n)` in
  mk_eq(`ht_flt_goal:term`,ht_flt_term tm));;

let ht_flt_axioms = new_definition
 (let ax th tm =
    if dest_thm th <> ([],tm) then failwith "unexpected host axiom";
    ht_flt_term tm in
  mk_eq(`ht_flt_axioms:term list`,
    mk_list([ax ETA_AX `!t:A->B. (\x. t x) = t`;
             ax SELECT_AX `!P (x:A). P x ==> P((@) P)`;
             ax INFINITY_AX `?f:ind->ind. ONE_ONE f /\ ~(ONTO f)`],`:term`)));;

let ht_flt_plan = new_definition
 (let constant name =
    let def = find (fun t -> fst(dest_const(lhs(concl t))) = name) (definitions()) in
    let l,r = dest_eq(concl def) in
    if hyp def <> [] || type_of l <> type_of r then failwith "unexpected definition";
    list_mk_comb(`HDefine`,[mk_string name;ht_flt_term r]) in
  let prod = mk_comb(`HSubset "prod" 1 "ABS_prod" "REP_prod" ["A";"B"]`,
      ht_flt_term `\x. ?(a:A) (b:B). x = mk_pair a b`)
  and num = mk_comb(`HSubset "num" 2 "mk_num" "dest_num" []`,ht_flt_term `NUM_REP`) in
  let entries =
    map constant ["T";"/\\";"==>";"!";"?";"\\/";"F";"~";"mk_pair"] @
    [prod] @ map constant [",";"ONE_ONE";"ONTO";"IND_SUC";"IND_0";"NUM_REP"] @
    [num] @ map constant ["_0";"SUC";"NUMERAL";"BIT0";"BIT1";"+";"*";"EXP";"<="] in
  mk_eq(`ht_flt_plan:ht_entry list`,mk_list(rev entries,`:ht_entry`)));;

let ht_flt_compute = ht_language_compute [ht_flt_goal;ht_flt_axioms;ht_flt_plan];;

let HT_FLT_GOAL = EQT_ELIM(ht_flt_compute
 `ht_wt ht_flt_goal /\ typeof ht_flt_goal = Bool /\
  ht_in_language ht_flt_plan ht_flt_goal /\ ht_closed_rhs ht_flt_goal`);;

let HT_FLT_AXIOMS = EQT_ELIM(ht_flt_compute
 `ALL (\p. ht_wt p /\ typeof p = Bool /\ ht_in_language ht_flt_plan p /\ ht_closed_rhs p)
      ht_flt_axioms`);;

let HT_FLT_SIGNATURE = EQT_ELIM(ht_flt_compute `ht_signature ht_flt_plan`);;
