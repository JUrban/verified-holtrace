(* The assembler need not be trusted. The only program premise is the
   actual instruction at each index, including every call destination.
   All procedure hypotheses are eliminated by one simultaneous induction. *)
needs "../../proof/rq_emit.ml";;

let rq_balanced f xs =
  let rec combine = function
    | [] -> failwith "rq_balanced"
    | [a] -> a
    | xs -> let l,r = chop_list (length xs / 2) xs in f (combine l) (combine r) in
  combine xs;;

let rq_proposition name params clauses =
  let ty = itlist (mk_fun_ty o type_of) params `:bool` in
  let rhs = rq_balanced (curry mk_conj) clauses in
  new_definition(mk_eq(list_mk_comb(mk_var(name,ty),params),rhs));;

let rq_given th =
  Array.of_list (CONJUNCTS (EQ_MP th (ASSUME(lhs(concl th)))));;

let rq_insn i (op,k,j) =
  mk_eq(mk_comb(rq_codevar,rq_num i),mk_pair(rq_num op,mk_pair(rq_num k,rq_num j)));;

let rq_prove_image symbol src code procs =
  let keys = Array.of_list (map fst src) in
  let image = rq_proposition (symbol^"_image") [rq_codevar]
    (Array.to_list(Array.mapi rq_insn code)) in
  let invariant = rq_proposition (symbol^"_invariant") [rq_codevar;rq_clock]
    (Array.to_list(Array.mapi (fun i (pc,_) -> rq_spec rq_clock pc keys.(i)) procs)) in
  let image_eq = SPEC rq_codevar image in
  let inv h = SPECL [rq_codevar;h] invariant in
  let lines = rq_given image_eq and hypotheses = rq_given (inv rq_clock) in
  let context = {fetch=Array.get lines;invoke=Array.get hypotheses} in
  let combine h f =
    let results = Array.mapi f procs in
    EQ_MP (SYM(inv h)) (rq_balanced CONJ (Array.to_list results)) in
  let start i (pc,_) =
    let t,vs = keys.(i) in
    GENL vs (SPECL [rq_codevar;rq_num pc;rq_cells_list(map rq_repr vs);rq_repr t]
                     RQ_PROC_ZERO) in
  let step i (_,f) =
    if i mod 25 = 0 then Printf.printf "Checking procedure %d/%d\n%!" i (Array.length procs);
    try f context
    with Failure e -> failwith (string_of_int i^" "^string_of_term(fst keys.(i))^": "^e) in
  let base = combine (rq_num 0) start in
  let succ = combine rq_time step in
  let ind = CONJ base (GEN rq_clock (DISCH (lhs(concl(inv rq_clock))) succ)) in
  let all = MP (SPEC (rator(concl base)) num_INDUCTION) ind in
  let main = el 0 (CONJUNCTS (EQ_MP (inv rq_clock) (SPEC rq_clock all))) in
  let close th = GEN rq_codevar (DISCH (lhs(concl image_eq)) th) in
  image,invariant,close (GEN rq_clock main),close lines.(0);;

let rq_all_proofs = rq_prove_image "rq";;

let rq_text code =
  String.concat "" (Array.to_list(Array.map(fun (op,k,j) ->
    if op < 0 || op > 18 || k < 0 || k >= 65536 || j < 0 || j >= 65536
    then failwith "rq_text: word out of range"
    else Printf.sprintf "RQ(%d,%d,%d)\n" op k j) code));;
