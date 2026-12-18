(* A single kernel session for closed cuts. Only earlier HTL_ exports
   without hypotheses can answer imports. The hash is just an index. *)
let link_name s =
  let rec walk k h =
    if k = String.length s then h else
    walk (k+1) ((h*37 + Char.code (String.get s k)) mod 131071) in
  walk 0 0;;

let rec link_hash depth t =
  if depth = 0 then 1
  else if is_const t then let name,ty = dest_const t in link_name name
  else if is_var t then let name,ty = dest_var t in 2 * link_name name + 1
  else
    let a,b = if is_abs t then dest_abs t else dest_comb t in
    (link_hash (depth-1) a * 211 + link_hash (depth-1) b * 73 + 3) mod 131071;;

let rec link_find k xs =
  match xs with
  | [] -> None
  | (key,v)::rest -> if k = key then Some v else link_find k rest;;

let rec link_thm t xs =
  match xs with
  | [] -> None
  | p::rest -> if hyp p = [] && concl p = t then Some p else link_thm t rest;;

let replay_segments files =
  let table = Array.make 131071 [] in
  let defs = ref [] in let typedefs = ref [] in
  let rec segment number remaining =
    match remaining with
    | [] -> failwith "no segment"
    | (file,nt,nm,np,expected)::rest ->
      let pending = ref [] in let exports = ref 0 in let imports = ref 0 in
      let export name p =
        if String.length name >= 4 && String.sub name 0 4 = "HTL_" then
          (require (hyp p = [] && name = "HTL_" ^ string_of_int (!exports+1)) "HTL export";
           exports := !exports+1;
           pending := p::(!pending))
        else failwith "unexpected name" in
      let resolve t =
        match link_thm t (axioms ()) with
        | Some p -> p
        | None ->
          if number = 1 then typed_axiom t else
          (match link_thm t (Array.get table (link_hash 9 t mod 131071)) with
           | Some p -> imports := !imports+1; p
           | None -> failwith "missing import") in
      let define name t =
        match link_find name (!defs) with
        | Some (old,p) -> require (old = t) "definition mismatch"; p
        | None ->
            let p = new_basic_definition t in
            defs := (name,(t,p))::(!defs); p in
      let define_type name a b vars ty r p =
        let fields = (a,b,vars,ty,r) in
        match link_find name (!typedefs) with
        | Some (old,pair) -> require (old = fields) "type definition mismatch"; pair
        | None ->
            let pair = new_basic_type_definition name (a,b) p in
            typedefs := (name,(fields,pair))::(!typedefs); pair in
      print_endline ("START_CUT " ^ string_of_int number);
      let result,name = replay_with export resolve define define_type file nt nm np in
      require (List.length (axioms ()) = 3 && !exports = expected) "context";
      let rec commit xs =
        match xs with
        | [] -> ()
        | p::more ->
            let i = link_hash 9 (concl p) mod 131071 in
            Array.set table i (p::Array.get table i);
            commit more in
      commit (!pending);
      print_endline ("LINKED_CUT " ^ string_of_int number ^ " " ^ string_of_int (!exports) ^
          " " ^ string_of_int (!imports) ^ " " ^ string_of_int (List.length (!defs)) ^
          " " ^ string_of_int (List.length (!typedefs)));
      if rest = [] then result else segment (number+1) rest in
  segment 1 files;;
