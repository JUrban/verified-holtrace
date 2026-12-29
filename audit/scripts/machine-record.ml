(* In a private, non-HOLTrace HOL Light run. Observe declaration order and
   the source file of each successful call. Save the actual kernel results,
   including the second bijection law of each introduced type. *)
let ht_source_file = ref "";;
let () =
  let loader = !Hol_loader.file_loader in
  Hol_loader.file_loader :=
    (fun path ->
       let old = !ht_source_file in
       ht_source_file := path;
       Fun.protect ~finally:(fun () -> ht_source_file := old)
         (fun () -> loader path));;

let ht_declarations_seen = ref ([]:(string * string list * thm) list);;

let new_basic_definition tm =
  let th = new_basic_definition tm in
  ht_declarations_seen := (!ht_source_file,[],th):: !ht_declarations_seen;
  th;;

let new_basic_type_definition name ((a,r) as names) th =
  let laws = new_basic_type_definition name names th in
  ht_declarations_seen := (!ht_source_file,[name;a;r],snd laws):: !ht_declarations_seen;
  laws;;

(* Same typed, length-prefixed syntax as benchmark/candle/identity.ml.
   Stream it so a long list of bytes does not cause quadratic copying. *)
let ht_write_declarations path goal =
  let out = open_out_bin path in
  let emit = output_string out in
  let number n = emit (string_of_int n); emit ":" in
  let name s = number (String.length s); emit s in
  let rec ty = function
      Tyvar n -> emit "v"; name n
    | Tyapp(n,l) -> emit "c"; name n; number (List.length l); List.iter ty l in
  let rec tm = function
      Var(n,t) -> emit "d"; name n; ty t
    | Const(n,t) -> emit "c"; name n; ty t
    | Comb(x,y) -> emit "e"; tm x; tm y
    | Abs(x,y) -> emit "f"; tm x; tm y in
  let statement th =
    if hyp th <> [] then failwith "hypotheses";
    tm (concl th); emit "\n" in
  let cs = ref [] and ts = ref [] in
  List.iter (fun (file,ns,th) ->
    (match ns with
     | [] -> emit "C"; cs := th:: !cs
     | [n;a;r] -> emit "A"; ts := n:: !ts
     | _ -> failwith "declaration");
    name file; List.iter name ns; statement th)
    (List.rev !ht_declarations_seen);
  if !cs <> definitions() then failwith "missing definition";
  (* ind is introduced after 1 and prod, separately from subset types. *)
  if !ts @ ["bool";"fun"] <>
       List.filter (fun n -> n <> "ind") (List.map fst (types())) then
    failwith "missing type";
  List.iter (fun th -> emit "X"; statement th) (List.rev (axioms()));
  emit "G"; statement goal;
  close_out out;;
