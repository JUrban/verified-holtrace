(* The shared premise binds the individual interpretation to a
   countable domain. The model construction is polymorphic in it. *)
needs "../proof/host_logic.ml";;

let ht_host_context = new_definition
 `ht_host_context (u:ht_cosmos) (e:num->A) es ops c <=>
    ht_universe_ok u /\ ht_emb u e /\ ht_pflt_result es /\
    ht_realizes u (ht_carrier e) es ops c`;;

let ht_host_hyp = `ht_host_context (u:ht_cosmos) e es ops c`;;
let ht_host_facts = CONJUNCTS (REWRITE_RULE[ht_host_context] (ASSUME ht_host_hyp));;
let ht_host_zero = CONJUNCT1(CONJUNCT2 (REWRITE_RULE[ht_realizes] (last ht_host_facts)));;

let ht_host_member =
  let in_plan = CONJUNCT1(CONJUNCT2 (REWRITE_RULE[ht_pflt_result] (el 2 ht_host_facts))) in
  fun entry ->
    let rule = SPEC entry in_plan in
    MP rule (prove(lhand(concl rule),REWRITE_TAC[ht_pflt_plan;MEM]));;

(* Supply the membership proofs for exactly the constant equations
   required by the rule, using the checked Fermat slice. *)
let ht_host_rule th =
  let raw = INST [`ht_carrier (e:num->A)`,`i:A->bool`] (SPEC_ALL th) in
  let fetch t =
    try find (fun f -> concl f = t) ht_host_facts
    with Failure _ -> ht_host_member (rand(rator t)) in
  MP raw (end_itlist CONJ (map fetch (conjuncts(lhand(concl raw)))));;

let ht_host_logic = map ht_host_rule
  [HT_PIN_TRUE;HT_PIN_AND;HT_PIN_ALL;HT_PIN_IMP;HT_PIN_NOT;HT_PIN_EXISTS];;

let ht_lift_rules = [HT_LIFT_EQ;HT_LIFT_AND;HT_LIFT_IMP;HT_LIFT_NOT;
                     HT_LIFT_ALL;HT_LIFT_EXISTS;HT_LIFT_CHOICE];;

(* Evaluate applications from the leaves upwards. When abstracting,
   prove the equation at the encoding of an arbitrary host argument
   and discharge the binder by HT_FMAP_LAMBDA. *)
let ht_lift_conv laws =
  let rules = laws @ ht_lift_rules @ ht_emb_simps in
  let simplify = GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 10 rules in
  let rec walk t =
    let h,args = strip_comb t in
    match h,args with
      Const("ht_ulam",_),[u;s;f] when is_abs f && is_comb s &&
                                       is_const(rator s) && fst(dest_const(rator s)) = "ht_carrier" ->
        let enc = rand s in
        let names = map (fst o dest_var) (frees t) in
        let rec fresh n = if mem n names then fresh (n^"'") else n in
        let x = mk_var(fresh "x",fst(dest_fun_ty(type_of enc))) in
        let step = BETA_CONV (mk_comb(f,mk_comb(enc,x))) in
        let body = CONV_RULE (RAND_CONV lift) step in
        let d,y = dest_comb(rhs(concl body)) in
        let g = mk_abs(x,y) in
        let rule = ISPECL [u;enc;d;f;g] HT_FMAP_LAMBDA in
        let ok,rest = dest_conj(lhand(concl rule)) in
        let emb,point = dest_conj rest in
        let pt = concl (SPEC x (ASSUME point)) in
        let beta = RAND_CONV (RAND_CONV BETA_CONV) pt in
        let pointwise = GEN x (EQ_MP (SYM beta) body) in
        MP rule (CONJ (EQT_ELIM (simplify ok)) (CONJ (EQT_ELIM (simplify emb)) pointwise))
    | Const("ht_uapp",_),[_;f;x] ->
        let combined = MK_COMB (AP_TERM (rator(rator t)) (walk f),walk x) in
        CONV_RULE (RAND_CONV simplify) combined
    | _ -> REFL t
  and lift tm =
    let first = simplify tm in
    TRANS first (walk(rhs(concl first))) in
  lift;;

let ht_host_pin name deps =
  let th = ht_host_rule (ht_pin_at name) in
  let facts = ht_host_zero::ht_domain::(ht_host_logic @ deps @ ht_host_facts) in
  CONV_RULE (RAND_CONV (ht_lift_conv facts)) th;;
