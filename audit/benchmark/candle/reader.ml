(* Timing probe for pinned, prechecked HOLTrace inputs only. Each reference
   still goes through a bounds check. No assumption is imported by name. *)
let require b msg = if b then () else failwith msg;;

let rec match_type pat ty acc =
  if is_vartype pat then (ty,pat)::acc
  else
    let a,xs = dest_type pat in
    let b,ys = dest_type ty in
    let rec args l r z =
      match l,r with
      | [],[] -> z
      | x::xt,y::yt -> args xt yt (match_type x y z)
      | _ -> failwith "type arity" in
    require (a = b) "type name";
    args xs ys acc;;

let constant name ty =
  let t = mk_const (name,match_type (get_const_type name) ty []) in
  require (type_of t = ty) "wrong constant instance";
  t;;

let slot s i n =
  let stop = String.length s - 1 in
  let rec number j v =
    if j >= stop then (j,v) else
    let c = Char.code (String.get s j) in
    if c = 32 then (j+1,v)
    else if 48 <= c && c <= 57 then number (j+1) (v*32+c-48)
    else if 65 <= c && c <= 86 then number (j+1) (v*32+c-55)
    else (j,v) in
  require (i < stop) "missing index";
  let j,x =
    match String.get s i with
    | '!' -> (i+1,n-1)
    | '@' -> (i+1,n-2)
    | '#' -> (i+1,n-3)
    | '$' -> (i+1,n-4)
    | '%' -> (i+1,n-5)
    | '^' -> (i+1,n-6)
    | '&' -> (i+1,n-7)
    | '*' -> (i+1,n-8)
    | '(' -> (i+1,n-9)
    | ')' -> (i+1,n-10)
    | '-' -> let k,y = number (i+1) 0 in (k,n-y)
    | _ -> number i 0 in
  require (i < j && 0 <= x && (n < 0 || x < n)) "bad index";
  j,x;;

let at s i arr n =
  let j,x = slot s i n in j,Array.get arr x;;

let rec sub_pairs s i arr n =
  if i = String.length s - 1 then [] else
  let j,v = at s i arr n in
  let k,t = at s j arr n in
  (t,v)::sub_pairs s k arr n;;

let tail_name s i = String.sub s i (String.length s - 1 - i);;

let type_names s i =
  let rec part start j =
    if j = String.length s - 1 then []
    else if String.get s j = ']' then String.sub s start (j-start)::part (j+1) (j+1)
    else part start (j+1) in
  match part i i with
  | ""::a::b::c::rest -> (a,b,c,rest)
  | _ -> failwith "type fields";;

let typed_axiom t =
  let text = ht_tm t in
  require (List.mem text [eta;select_axiom;infinity]) "unrecognized axiom";
  new_axiom t;;

let append_entry entries used item =
  Array.set entries (!used) item;
  used := !used + 1;;

let hyp_order = ref 0;;
let hyp_alpha = ref 0;;
let concl_alpha = ref 0;;

let read_claim s terms nt =
  let rec scan i acc =
    let j,t = at s i terms nt in
    if j = String.length s - 1 then (List.rev acc,t) else scan j (t::acc) in
  scan 1 [];;

let check_claim h c hs p =
  (if c = p then () else
    (require (aconv c p) "claim conclusion"; concl_alpha := !concl_alpha + 1));
  if h = hs then () else
  if List.length h = List.length hs && List.for_all (fun t -> List.mem t hs) h &&
     List.for_all (fun t -> List.mem t h) hs then hyp_order := !hyp_order + 1
  else
    let covers a b = List.for_all (fun t -> List.exists (aconv t) b) a in
    require (covers h hs && covers hs h) "claim hypotheses";
    hyp_alpha := !hyp_alpha + 1;;

let ordinary_claim line s terms nt th =
  let h,c = read_claim s terms nt in
  let hs,p = dest_thm th in
  check_claim h c hs p;
  th;;

let replay_core compact certify export resolve define define_type file type_limit term_limit theorem_limit =
  hyp_order := 0; hyp_alpha := 0; concl_alpha := 0;
  let dummy = mk_const ("=",[]) in
  let dummy_th = REFL dummy in
  let types = Array.make type_limit bool_ty in
  let terms = Array.make term_limit dummy in
  let proofs = Array.make theorem_limit dummy_th in
  let typedefs = Array.make 1024 dummy_th in
  let nt = ref 0 in let nm = ref 0 in let np = ref 0 in let nd = ref 0 in
  let line = ref 1 in let names = ref 0 in
  let pending = ref None in
  let queue th = pending := Some th in
  let latest_name = ref "" in
  let fd = open_in file in
  let process s =
    let tag = String.get s 0 in
    let finish j = require (j = String.length s - 1) "extra characters" in
    let tm i = at s i terms (!nm) in
    let th i = at s i proofs (!np) in
    if tag = 'a' then append_entry types nt (mk_vartype (tail_name s 1))
    else if tag = 'b' then
      let i,n = slot s 1 (-1) in
      let rec args j left acc =
        if left = 0 then mk_type (tail_name s j,List.rev acc) else
        let k,a = at s j types (!nt) in
        args k (left-1) (a::acc) in
      append_entry types nt (args i n [])
    else if tag = 'c' || tag = 'd' || tag = 'e' || tag = 'f' then
      let i,ty = at s 1 types (!nt) in
      let t =
        if tag = 'c' then constant (tail_name s i) ty
        else if tag = 'd' then mk_var (tail_name s i,ty)
        else
          let j,a = tm i in let k,b = tm j in
          let result = if tag = 'e' then mk_comb (a,b) else mk_abs (a,b) in
          finish k;
          require (type_of result = ty) "wrong term type";
          result in
      append_entry terms nm (compact (!nm) t)
    else if tag = 't' then
      (match !pending with
       | None -> failwith "no pending rule"
       | Some p ->
           let checked = certify (!line) s terms (!nm) p in
           append_entry proofs np checked;
           pending := None)
    else if tag = '/' then
      let i,j = slot s 1 (!np) in
      export (tail_name s i) (Array.get proofs j);
      names := !names + 1;
      if j = !np - 1 then latest_name := tail_name s i else ()
    else if tag = 'S' || tag = 'T' then
      let i,p = th 1 in
      if tag = 'S' then queue (INST (sub_pairs s i terms (!nm)) p)
      else queue (INST_TYPE (sub_pairs s i types (!nt)) p)
    else if tag = 'P' || tag = 'V' || tag = 'E' || tag = 'Z' then
      let i,p = th 1 in let j,q = th i in
      finish j;
      queue (if tag = 'P' then EQ_MP p q else if tag = 'V' then TRANS p q
        else if tag = 'E' then MK_COMB (p,q) else DEDUCT_ANTISYM_RULE p q)
    else if tag = 'F' then
      let i,v = tm 1 in let j,p = th i in
      finish j; queue (ABS v p)
    else if tag = 'C' then
      let i,t = tm 1 in let v,rhs = dest_eq t in
      let name,ty = dest_var v in
      require (name = tail_name s i) "definition name";
      queue (define name t)
    else if tag = 'A' then
      let i,ty = at s 1 types (!nt) in
      let j,r = tm i in let k,p = th j in
      let body,arg = dest_comb (concl p) in
      let name,a,b,rest = type_names s k in
      require (hyp p = [] && body = r && type_of arg = ty) "type witness";
      let u,v = define_type name a b rest ty r p in
      append_entry typedefs nd v; queue u
    else if tag = 'D' then
      let i,p = at s 1 typedefs (!nd) in finish i; queue p
    else
      let i,v = tm 1 in finish i;
      queue (if tag = 'U' then ASSUME v else if tag = 'R' then REFL v
             else if tag = 'B' then BETA v else if tag = 'X' then resolve v
             else failwith "unsupported opcode") in
  let rec loop () =
    match Text_io.inputLine fd with
    | None -> ()
    | Some s ->
      line := !line + 1;
      (try process s with Failure msg ->
         failwith (string_of_int (!line) ^ " " ^ s ^ " " ^ msg));
      loop () in
  require (input_line fd = "HOLTrace 1\n") "header";
  loop ();
  close_in fd;
  require (!pending = None) "pending rule";
  let result = Array.get proofs (!np - 1) in
  print_endline ("COUNTS " ^ string_of_int (!line) ^ " " ^ string_of_int (!nt) ^ " " ^
    string_of_int (!nm) ^ " " ^ string_of_int (!np) ^ " " ^ string_of_int (!nd) ^ " " ^
    string_of_int (!names) ^ " " ^ string_of_int (List.length (axioms ())));
  print_endline ("DIFFERENCES " ^ string_of_int (!hyp_order) ^ " " ^
    string_of_int (!hyp_alpha) ^ " " ^ string_of_int (!concl_alpha));
  result,!latest_name;;

let replay_with export resolve define define_type =
  replay_core (fun i tm -> tm) ordinary_claim export resolve define define_type;;

let replay file type_limit term_limit theorem_limit =
  replay_with (fun name th -> ()) typed_axiom (fun name t -> new_basic_definition t)
    (fun name a b rest ty r p -> new_basic_type_definition name (a,b) p)
    file type_limit term_limit theorem_limit;;
