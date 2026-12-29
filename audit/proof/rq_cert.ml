(* The emitting pass is untrusted. These rules reconstruct a proof of
   every path from its instructions, using only the facts of the current
   program and the procedure specifications for one less tick. *)
needs "../../proof/rq_source.ml";;

let RQ_ABORT = prove
 (`!c h i s j t. c i = (18,0,0) ==> rq_flow c h i s j t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rq_flow] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[rq_runs;FST;ARITH]);;

let RQ_CONDITIONAL = prove
 (`!c h i a b s j e (x:A) y p.
    c i = (7,a,b) ==>
    rq_flow c h a s j (CONS (e x) s) ==> rq_flow c h b s j (CONS (e y) s) ==>
    rq_flow c h i (CONS (rq_bool p) s) j (CONS (e (if p then x else y)) s)`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC (SPECL [`c:num->num#num#num`;`h:num`;`i:num`;`a:num`;`b:num`;
      `s:rq_data list`;`CONS ((e:A->rq_data) x) s`;`CONS ((e:A->rq_data) y) s`;`j:num`] RQ_CHOOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:bool`) THEN
  BOOL_CASES_TAC `p:bool` THEN ASM_REWRITE_TAC[]);;

let rq_codevar = `rqcode:num->num#num#num`;;
let rq_clock = `rqticks:num`;;
let rq_time = `SUC rqticks`;;
let rq_return = `rqret:num`;;
let rq_stack = `rqstack:rq_data list`;;
let rq_num = mk_small_numeral;;
let rq_atom n = mk_comb(`RQAtom`,n);;
let rq_cells es s = itlist (fun v t -> mk_cons v t) es s;;
let rq_cells_list es = mk_list(es,`:rq_data`);;

let rq_join p q =
  let _,args = strip_comb(concl p) and _,bs = strip_comb(concl q) in
  MP (MP (SPECL (args @ [el 4 bs;el 5 bs]) RQ_FLOW_TRANS) p) q;;

let rq_out th = rand(concl th);;
let rq_top th = rand(rator(rq_out th));;
let rq_change_stack eq th = EQ_MP (AP_TERM (rator(concl th)) eq) th;;
let rq_change_top eq th =
  let s = rq_out th in
  rq_change_stack (AP_THM (AP_TERM (rator(rator s)) eq) (rand s)) th;;

let rq_ctors =
  let arr = flat (map (CONJUNCTS o SPEC_ALL)
    [rq_type;rq_term;rq_ref;rq_local;rq_entry;rq_rule;rq_request;
     rq_option;rq_list;rq_prod;rq_branch]) in
  map (fun th -> rq_name(rand(lhs(concl th))),th) arr;;

let rq_ctor_eq tm =
  if type_of tm = `:bool` then REWRITE_CONV[rq_bool] (rq_repr tm)
  else if type_of tm = `:char` then
    (REWRITE_CONV[rq_char;ht_ascii] THENC NUM_REDUCE_CONV) (rq_repr tm)
  else REWR_CONV (assoc (rq_name tm) rq_ctors) (rq_repr tm);;

(* Use only the outer constructor. Expanding encodings recursively
   here would destroy sharing in the proof of the next field access. *)
let rq_expose v =
  if mem (rq_name v) ["RQAtom";"RQPair"] then REFL v else rq_ctor_eq (rand v);;

let rq_code_args fact =
  let a,b = dest_eq(concl fact) in
  let op,kj = dest_pair b in
  dest_small_numeral op,rand a,fst(dest_pair kj),snd(dest_pair kj);;

let rq_index k s =
  let rec el_at n st =
    if n = 0 then SPECL [rand(rator st);rand st] RQ_EL_ZERO else
    let l = rq_num (n-1) in
    let rule = SPECL [l;rq_num n;rand(rator st);rand st] RQ_EL_STEP in
    TRANS (MP rule (NUM_SUC_CONV(mk_comb(`SUC`,l)))) (el_at (n-1) (rand st)) in
  el_at (dest_small_numeral k) s;;

let rq_step_thm fact s =
  let op,i,k,j = rq_code_args fact in
  let apply th extra =
    MP (INST ([rq_codevar,`c:num->num#num#num`;rq_time,`h:num`;
               i,`i:num`;k,`k:num`;j,`j:num`] @ extra) th) fact in
  let top t = rand(rator t) in
  let push th = apply th [s,`s:rq_data list`]
  and unary th = apply th [top s,`a:rq_data`;rand s,`s:rq_data list`]
  and binary th = apply th [top s,`a:rq_data`;top(rand s),`b:rq_data`;rand(rand s),`s:rq_data list`]
  and arithmetic th = apply th [rand(top s),`m:num`;rand(top(rand s)),`n:num`;
                                 rand(rand s),`s:rq_data list`]
  and atom th = apply th [rand(top s),`m:num`;rand s,`s:rq_data list`] in
  match op with
  | 1 -> push RQ_PUSH
  | 2 -> rq_change_top (rq_index k s) (push RQ_COPY)
  | 3 | 4 | 8 ->
      let th = unary (if op = 3 then RQ_LEFT else if op = 4 then RQ_RIGHT else RQ_NODE) in
      let conv = if op = 8 then RAND_CONV (RAND_CONV rq_expose) else RAND_CONV rq_expose in
      let eq = (conv THENC PURE_REWRITE_CONV[rq_node;rq_left;rq_right]) (rq_top th) in
      rq_change_top eq th
  | 5 -> binary RQ_PAIR
  | 7 -> let th = apply RQ_IF [rand(top s),`b:bool`;rand s,`s:rq_data list`] in
         CONV_RULE (RATOR_CONV (RAND_CONV (PURE_REWRITE_CONV[COND_CLAUSES]))) th
  | 9 -> arithmetic RQ_PLUS
  | 10 -> arithmetic RQ_MINUS
  | 11 -> arithmetic RQ_LT
  | 12 -> binary RQ_EQ
  | 13 -> atom RQ_SHIFT
  | 14 -> atom RQ_FITS
  | 15 -> atom RQ_CHAR
  | _ -> failwith "rq_step_thm";;

let rq_return_thm fact args st =
  let _,i,_,j = rq_code_args fact in
  let th = SPECL [rq_codevar;rq_time;i;j;rq_return;rq_cells_list args;rq_stack;rand(rator st)]
                  RQ_EL_RETURN in
  let cv = REWRITE_CONV [LENGTH;APPEND] THENC NUM_REDUCE_CONV in
  let rule = CONV_RULE (LAND_CONV cv THENC RAND_CONV
    (RATOR_CONV(RATOR_CONV(RAND_CONV(RAND_CONV(RAND_CONV(PURE_REWRITE_CONV[APPEND]))))))) th in
  MP rule fact;;
