(* Diagnostic recorder for the pinned OCaml 4.14 toplevel.
   The first index denotes the executing phrase. The second denotes the
   phrase that supplied the primitive function, even when passed as a value. *)
open Parsetree

let prefix = Sys.getenv "HOLTRACE_SAVE"
let table = open_out (prefix ^ ".tsv")
let codes = open_out_bin (prefix ^ ".ids")
let active = ref 0
let caller = ref 0
let last = ref 0
let allocate file line name =
  incr last;
  Printf.fprintf table "%d\t%s\t%d\t%s\n" !last (Filename.basename file) line name;
  !last

let claim () =
  output_binary_int codes !active;
  output_binary_int codes !caller

let finish () = close_out table; close_out codes

let with_site scope id invoke =
  let saved = !scope in
  scope := id;
  match invoke () with
  | value -> scope := saved; value
  | exception ex -> scope := saved; raise ex

let unary id f x = with_site caller id (fun () -> f x)
let binary id f x y = with_site caller id (fun () -> f x y)
let ternary id f x y z = with_site caller id (fun () -> f x y z)

let wrapper = function
  | "REFL" | "BETA" | "MK_COMB" | "ASSUME" | "new_axiom"
  | "new_basic_definition" -> Some "unary"
  | "TRANS" | "ABS" | "EQ_MP" | "DEDUCT_ANTISYM_RULE"
  | "INST_TYPE" | "INST" -> Some "binary"
  | "new_basic_type_definition" -> Some "ternary"
  | _ -> None

let rec pattern p =
  match p.ppat_desc with
  | Ppat_var v -> v.txt
  | Ppat_constraint (p,_) -> pattern p
  | Ppat_tuple ps -> String.concat "," (List.map pattern ps)
  | _ -> "-"

let name item =
  match item.pstr_desc with
  | Pstr_value (_,vs) -> String.concat "," (List.map (fun v -> pattern v.pvb_pat) vs)
  | Pstr_module m -> Option.value ~default:"-" m.pmb_name.txt
  | _ -> "-"

let rewrite id =
  let expr self e =
    let loc = e.pexp_loc in
    match e.pexp_desc with
    | Pexp_ident {txt=Longident.Lident n;_} when Option.is_some (wrapper n) ->
        let f = Longident.Ldot (Longident.Lident "Origin", Option.get (wrapper n)) in
        let fn = Ast_helper.Exp.ident ~loc (Location.mkloc f loc) in
        let i = Ast_helper.Exp.constant ~loc (Ast_helper.Const.int id) in
        Ast_helper.Exp.apply ~loc fn [Asttypes.Nolabel,i; Asttypes.Nolabel,e]
    | _ -> Ast_mapper.default_mapper.expr self e
  in {Ast_mapper.default_mapper with expr}

let execute file print ppf ph =
  match ph with
  | Ptop_def (item::_ as items) ->
      let id = allocate file item.pstr_loc.loc_start.pos_lnum (name item) in
      let mapper = rewrite id in
      let tagged = Ptop_def (mapper.structure mapper items) in
      with_site active id (fun () -> Toploop.execute_phrase print ppf tagged)
  | _ -> Toploop.execute_phrase print ppf ph
