(* First-order code generator. Each fragment comes with a proof builder
   parameterized by the final addresses and smaller-clock hypotheses. *)
needs "../../proof/rq_cert.ml";;

type rq_facts = { fetch:int->thm; invoke:int->thm };;
type rq_frag = { addr:int; derive:rq_facts->term->thm };;

let rq_seq p q =
  {addr=p.addr;derive=fun c s ->
    let th = p.derive c s in rq_join th (q.derive c (rq_out th))};;

let rq_cast eq p =
  {addr=p.addr;derive=fun c s -> rq_change_top eq (p.derive c s)};;

let rq_one emit op k j =
  let i = emit op k j in
  {addr=i;derive=fun c -> rq_step_thm (c.fetch i)};;

let rq_load emit (offset,path) extra j =
  let rec load = function
    | [] -> failwith "rq_load"
    | [op,k] -> rq_one emit op k j
    | (op,k)::tail -> let q = load tail in rq_seq (rq_one emit op k q.addr) q in
  load ((2,offset+extra)::map (fun op -> op,0) path);;

let rq_compile_expr emit fid env =
  let rec expr depth tm j =
    match rq_view tm with
    | Rqvariable -> rq_load emit (assoc tm env) depth j
    | Rqconstructor _ ->
        if is_numeral tm then rq_one emit 1 (dest_small_numeral tm) j else
        let th = rq_ctor_eq tm in
        rq_cast (SYM th) (construct depth (rhs(concl th)) j)
    | Rqrewrite th ->
        rq_cast (SYM(AP_TERM (rq_encode(type_of tm)) th)) (expr depth (rhs(concl th)) j)
    | Rqprim (0,[x]) -> rq_cast (SPEC x rq_char) (expr depth x j)
    | Rqprim (op,xs) ->
        let p = args depth xs (rq_one emit op 0 j) in
        (match op,xs with
         | 12,[a;b] ->
             let th = SPECL [a;b] (rq_injective_ty (type_of a)) in
             rq_cast (AP_TERM `rq_bool` th) p
         | 14,[m] ->
             rq_cast (AP_TERM `rq_bool` (AP_TERM (mk_comb(`(<)`,m))
                       (SYM(NUM_REDUCE_CONV `2 EXP 64`)))) p
         | 15,[m] -> rq_cast (SYM(SPEC m RQ_CHAR_NUM)) p
         | _ -> p)
    | Rqif (p,x,y) ->
        let a = expr depth x j in
        let b = expr depth y j in
        let i = emit 7 a.addr b.addr in
        let branch c st =
          let s = rand st in
          let rule = ISPECL [rq_codevar;rq_time;rq_num i;rq_num a.addr;rq_num b.addr;
                             s;rq_num j;rq_encode(type_of x);x;y;p] RQ_CONDITIONAL in
          MP (MP (MP rule (c.fetch i)) (a.derive c s)) (b.derive c s) in
        rq_seq (expr depth p i) {addr=i;derive=branch}
    | Rqcall (key,xs) ->
        let id = fid key in
        let i = emit 16 (-1-id) j in
        let call c st =
          let fact = c.fetch i in
          let _,_,target,_ = rq_code_args fact in
          let s = funpow (length xs) rand st in
          let rule = SPECL [rq_codevar;rq_clock;rq_num i;target;rq_num j;
                            rq_cells_list(map rq_repr xs);rq_repr tm;s] RQ_FLOW_CALL in
          let th = MP (MP rule fact) (SPECL xs (c.invoke id)) in
          CONV_RULE (RATOR_CONV(RATOR_CONV(RAND_CONV(PURE_REWRITE_CONV[APPEND])))) th in
        args depth xs {addr=i;derive=call}
  and args depth xs q =
    match xs with
    | [] -> q
    | x::rest ->
        let p = expr (depth+length rest) x q.addr in
        args depth rest (rq_seq p q)
  and construct depth t j =
    match strip_comb t with
    | f,[n] when f = `RQAtom` && is_numeral n -> rq_one emit 1 (dest_small_numeral n) j
    | f,[a;b] when f = `RQPair` ->
        let q = rq_one emit 5 0 j in
        let p = construct (depth+1) a q.addr in
        rq_seq (construct depth b p.addr) (rq_seq p q)
    | _ -> expr depth (rand t) j in
  expr 0;;

(* The dispatch code is replayed with each constructor specialized.
   A wrong tag, offset, or edge therefore cannot certify the body. *)
let rq_select emit loc arms =
  let test op yes no = emit op 0 (emit 7 yes no) in
  let rec tags pair = function
    | [] -> 1
    | [_,i] -> i
    | (tag,i)::tail ->
        let next = test 12 i (tags pair tail) in
        let key = if pair then emit 3 0 next else next in
        emit 1 tag (rq_load emit loc 1 key).addr in
  let pairs,atoms = partition (fun (t,_) -> is_comb t) arms in
  let group pair ts = tags pair (map (fun (t,i) ->
    let u = rhs(concl(rq_ctor_eq t)) in
    let a = if pair then rand(rator u) else u in
    (try dest_small_numeral (rand a) with Failure _ -> 0),i) ts) in
  if pairs = [] then group false atoms
  else if atoms = [] then group true pairs
  else (rq_load emit loc 0 (test 8 (group true pairs) (group false atoms))).addr;;

let rq_fields env v pat =
  let offset,path = assoc v env in
  let rec tuple trail = function
    | [] -> []
    | [a] -> [a,(offset,trail)]
    | a::more -> (a,(offset,trail@[3]))::tuple (trail@[4]) more in
  let args = snd(strip_comb pat) in
  (match rq_name pat with
   | "," | "CONS" -> tuple path args
   | "SOME" -> tuple (path@[3]) args
   | _ -> tuple (path@[4]) args) @ env;;

let rq_dispatch c start stop s body =
  let rec path fuel i st =
    if i = stop then body st else
    if fuel = 0 then failwith "rq_dispatch: unexpected path" else
    let fact = c.fetch i in
    let op,_,_,_ = rq_code_args fact in
    let th = rq_step_thm fact st in
    let th = if op <> 12 then th else
      let cv = RAND_CONV (LAND_CONV rq_expose) THENC REWRITE_CONV[RQ_DATA_INJ;ARITH] in
      rq_change_top (cv (rq_top th)) th in
    let j = dest_small_numeral(rand(rator(concl th))) in
    rq_join th (path (fuel-1) j (rq_out th)) in
  path 10000 start s;;

let rq_combine v goal branches =
  let rec branch vars th result =
    match vars with
    | [] -> EQ_MP (SYM(SUBS_CONV [th] goal)) result
    | x::tail ->
        let y,b = dest_exists(concl th) in
        CHOOSE (x,th) (branch tail (ASSUME(vsubst [x,y] b)) result) in
  let rec cases_thm th = function
    | [] -> failwith "rq_combine"
    | [pat,t] -> branch (snd(strip_comb pat)) th t
    | h::tail ->
        let a,b = dest_disj(concl th) in
        DISJ_CASES th (cases_thm (ASSUME a) [h]) (cases_thm (ASSUME b) tail) in
  cases_thm (ISPEC v (cases(fst(dest_type(type_of v))))) branches;;

let rq_pre args = rq_cells (rq_atom rq_return::map rq_repr args) rq_stack;;
let rq_post tm = rq_cells [rq_repr tm] rq_stack;;
let rq_spec h i (tm,vs) =
  list_mk_forall(vs,list_mk_comb(`rq_proc`,
    [rq_codevar;h;rq_num i;rq_cells_list(map rq_repr vs);rq_repr tm]));;

let rq_compile_proc emit fid ((schema,params),tree) =
  let ret = emit 17 (length params) 0 in
  let rec compile env = function
    | Rqfail ->
        1,(fun c pc args tm ->
          rq_dispatch c pc 1 (rq_pre args) (fun s ->
            MP (SPECL [rq_codevar;rq_time;rq_num 1;s;rq_return;rq_post tm] RQ_ABORT)
               (c.fetch 1)))
    | Rqbody eq ->
        let t = rhs(concl eq) in
        let body = rq_compile_expr emit fid env t ret in
        let p = rq_cast (SYM(AP_TERM (rq_encode(type_of t)) eq)) body in
        p.addr,(fun c pc args tm ->
          rq_dispatch c pc p.addr (rq_pre args) (fun s ->
            let th = p.derive c s in
            rq_join th (rq_return_thm (c.fetch ret) (map rq_repr args) (rq_out th))))
    | Rqcases (v,alts) ->
        let arms = map (fun (pat,t) -> pat,compile (rq_fields env v pat) t) alts in
        let start = rq_select emit (assoc v env) (map (fun (p,(i,_)) -> p,i) arms) in
        start,(fun c pc args tm ->
          let goal = list_mk_comb(`rq_flow`,[rq_codevar;rq_time;rq_num pc;rq_pre args;
                                           rq_return;rq_post tm]) in
          let prove_arm (pat,(_,f)) =
            let subst = vsubst [pat,v] in
            pat,f c pc (map subst args) (subst tm) in
          rq_combine v goal (map prove_arm arms)) in
  let env = List.mapi (fun n v -> v,(n+1,[])) params in
  let start,make = compile env tree in
  let prove_proc c =
    let spec = snd(strip_forall (rq_spec rq_time start (schema,params))) in
    let eq = PURE_REWRITE_CONV[rq_proc;APPEND] spec in
    GENL params (EQ_MP (SYM eq) (GENL [rq_return;rq_stack] (make c start params schema))) in
  start,prove_proc;;

let rq_assemble src =
  let ids = Hashtbl.create 500 and pcs = Hashtbl.create 10000 in
  List.iteri (fun i (key,_) -> Hashtbl.add ids key i) src;
  let emit op k j =
    let ins = op,k,j in
    try Hashtbl.find pcs ins with Not_found ->
    let i = Hashtbl.length pcs in Hashtbl.add pcs ins i;i in
  ignore (emit 0 0 0);ignore (emit 18 0 0);
  let procs = Array.of_list (map (fun ((t,vs),tree) ->
    try rq_compile_proc emit (Hashtbl.find ids) ((t,vs),tree)
    with Failure e -> failwith (e^" in "^string_of_term t)) src) in
  let code = Array.make (Hashtbl.length pcs) (0,0,0) in
  Hashtbl.iter (fun (op,k,j) i ->
    code.(i) <- (op,(if k < 0 then fst procs.(-1-k) else k),j)) pcs;
  code,procs;;
