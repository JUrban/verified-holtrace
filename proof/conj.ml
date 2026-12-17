(* The exact 99-line prefix ending in the conjunction definition.
   Construct the expected raw equation independently of the parser. *)
needs "../proof/evaluate.ml";;

let ht_and_rhs =
  let tm =
   `let ty = Fun Bool (Fun Bool Bool) in
    let body = \x y. Abs "vf" ty (Comb (Comb (Var "vf" ty) x) y) in
    Abs "vp" Bool (Abs "vq" Bool
        (body (Var "vp" Bool) (Var "vq" Bool) ===
         body (Var "cT" Bool) (Var "cT" Bool)))` in
  rand(concl(ht_compute tm));;

let HT_NAMED_CONJ_FILE =
  let defs = fst(dest_pair(rand ht_truth_result)) in
  let rhs = ht_and_rhs in
  let expanded = rand(concl(ht_compute
    (vsubst [defs,`defs:(string#term#term)list`; rhs,`r:term`]
       `ht_erase (ht_flatten_ctx defs) r`))) in
  let body = rand expanded in
  let want = vsubst [defs,`defs:(string#term#term)list`;rhs,`r:term`;body,`b:term`]
    `SOME(CONS ("/\\",r,b:term) defs,[]:term list,
          Var (ht_const "/\\") (Fun Bool (Fun Bool Bool)) === r)` in
  ht_check_named (ht_fixture "../tests/conj.50") (rand(concl(ht_compute want)));;
