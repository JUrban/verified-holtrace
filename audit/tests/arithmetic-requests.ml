(* Ask a separate proof for seven arithmetic facts. The file is read
   before fermat-request.ml in the same independent export session. *)
do_list
  (fun (name,tm) -> holtrace_nameonethm(name,prove(tm,CHEAT_TAC)))
  ["REQUEST_EXP_ADD",`!x y z:num. x EXP (y + z) = x EXP y * x EXP z`;
   "REQUEST_MULT_ASSOC",`!x y z:num. x * (y * z) = (x * y) * z`;
   "REQUEST_DISTRIB",`!x y z:num. (x + y) * z = x * z + y * z`;
   "REQUEST_LE_ANTISYM",`!x y:num. (x <= y /\ y <= x) <=> x = y`;
   "REQUEST_LE_REFL",`!x:num. x <= x`;
   "REQUEST_ADD_ASSOC",`!x y z:num. x + (y + z) = (x + y) + z`;
   "REQUEST_ADD_SYM",`!x y:num. x + y = y + x`];;
