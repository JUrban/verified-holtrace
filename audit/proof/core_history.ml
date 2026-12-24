(* The independent target is reflected from the HOL Light library,
   without consulting a trace. Check all nine right-hand sides again in
   the object logic, including scope, closure and type variable conditions. *)
needs "../../proof/opaque_stream.ml";;
needs "../../proof/compute.ml";;
needs "../../proof/expect_tokens.ml";;

let rec ht_core_type ty =
  if is_vartype ty then mk_comb(`Tyvar`,mk_string(dest_vartype ty)) else
  match dest_type ty with
  | "bool",[] -> `Bool`
  | "ind",[] -> `Ind`
  | "fun",[a;b] -> list_mk_comb(`Fun`,[ht_core_type a;ht_core_type b])
  | _ -> failwith "unsupported type in core goal";;

let rec ht_core_term tm =
  if is_var tm then
    let x,ty = dest_var tm in list_mk_comb(`Var`,[mk_string ("v"^x);ht_core_type ty])
  else if is_const tm then
    match dest_const tm with
    | "=",ty -> mk_comb(`Equal`,ht_core_type (fst(dest_fun_ty ty)))
    | "@",ty -> mk_comb(`Select`,ht_core_type (snd(dest_fun_ty ty)))
    | x,ty -> list_mk_comb(`Var`,[mk_string ("c"^x);ht_core_type ty])
  else if is_comb tm then
    let f,a = dest_comb tm in list_mk_comb(`Comb`,[ht_core_term f;ht_core_term a])
  else let v,b = dest_abs tm in
    let x,ty = dest_var v in
    list_mk_comb(`Abs`,[mk_string ("v"^x);ht_core_type ty;ht_core_term b]);;

let ht_core_entries =
  map (fun th ->
    let l,r = dest_eq(concl th) in
    if hyp th <> [] then failwith "hypotheses on core definition";
    mk_pair(mk_string(fst(dest_const l)),ht_core_term r))
   [T_DEF;AND_DEF;IMP_DEF;FORALL_DEF;EXISTS_DEF;OR_DEF;F_DEF;NOT_DEF;EXISTS_UNIQUE_DEF];;

let ht_core_history = new_definition
 (mk_eq(`ht_core_history:(string#term)list`,mk_list(rev ht_core_entries,`:string#term`)));;

let ht_core_goal = new_definition
 (let tm = `(!x:A. P x ==> Q x) ==> ((?x. P x) ==> (?x. Q x))` in
  if dest_thm MONO_EXISTS <> ([],tm) then failwith "unexpected MONO_EXISTS";
  mk_eq(`ht_core_goal:term`,ht_core_term tm));;

let HT_CORE_SCOPE = prove
 (`(!env c cs ty.
    ht_in_scope env (Var (CONS c cs) ty) <=>
      c = HD "v" \/ c = HD "c" /\ ht_specializes env cs ty) /\
   (!env c cs ty b.
    ht_in_scope env (Abs (CONS c cs) ty b) <=> c = HD "v" /\ ht_in_scope env b)`,
  REWRITE_TAC[ht_in_scope;ht_user;ht_const;CONS_11] THEN MESON_TAC[]);;

let ht_core_compute =
  let cs = ht_pure_compset() in
  Compute.add_thms
   [ht_core_history;ht_core_goal;ht_history;ht_intro;ht_fresh;ht_tyvars;ht_tmvars;
    GSYM HT_SEALED_RHS;ht_sealed;ht_user_var;ht_specializes;ht_origin;ht_bindings;
    HT_CORE_SCOPE;CONJUNCT1(CONJUNCT2 ht_in_scope);
    CONJUNCT1(CONJUNCT2(CONJUNCT2 ht_in_scope));
    CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 ht_in_scope)));
    ht_expected_term;ht_expected_type;ht_expected_name;ht_user;ht_const;ht_defeq] cs;
  Compute.WEAK_CBV_CONV cs;;

let HT_CORE_HISTORY = EQT_ELIM(ht_core_compute `ht_history ht_core_history`);;

let HT_CORE_GOAL = EQT_ELIM(ht_core_compute
 `ht_wt ht_core_goal /\ typeof ht_core_goal = Bool /\ ht_in_scope ht_core_history ht_core_goal`);;

let ht_declaration_pin = new_definition
 `ht_declaration_pin (name,rhs) =
   (ht_text name,
    ht_expected_term (Var (ht_user name) (typeof rhs) === rhs),
    ht_expected_term (ht_defeq name rhs))`;;

let ht_core_target = new_definition
 `ht_core_target =
   (ht_expected_term ht_core_goal,MAP ht_declaration_pin (REVERSE ht_core_history))`;;

let HT_CORE_TARGET =
  let th = REWRITE_CONV [ht_core_target;ht_core_history;REVERSE;APPEND;MAP;ht_declaration_pin]
                         `ht_core_target` in
  TRANS th (ht_core_compute (rand(concl th)));;

let ht_pinned_text th =
  let vector tm = String.concat " " (map (string_of_int o dest_small_numeral) (dest_list tm)) in
  let out (tm:term) =
    let name,both = dest_pair tm in
    let intro,claim = dest_pair both in
    [vector name;vector intro;vector claim] in
  let goal,entries = dest_pair(rand(concl th)) in
  String.concat "\n" (vector goal :: flat (map out (dest_list entries))) ^ "\n";;

let ht_core_text = ht_pinned_text HT_CORE_TARGET;;

let () =
  if ht_fixture "../../tests/mono.tokens" <> ht_core_text then
    failwith "the compiled context input differs from HOL Light's core definitions and goal";;
