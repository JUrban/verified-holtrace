(* An injective serialization of the typed syntax, shared with HOL Light. *)
let ht_text s = string_of_int (String.length s) ^ ":" ^ s;;

let rec ht_ty ty =
  if is_vartype ty then "v" ^ ht_text (dest_vartype ty)
  else
    let name,args = dest_type ty in
    "c" ^ ht_text name ^ string_of_int (List.length args) ^ ":" ^
    String.concat "" (List.map ht_ty args);;

let rec ht_tm t =
  if is_var t then let name,ty = dest_var t in "d" ^ ht_text name ^ ht_ty ty
  else if is_const t then let name,ty = dest_const t in "c" ^ ht_text name ^ ht_ty ty
  else if is_comb t then let f,x = dest_comb t in "e" ^ ht_tm f ^ ht_tm x
  else let v,b = dest_abs t in "f" ^ ht_tm v ^ ht_tm b;;
