(* In a fresh session, request four theorems about the reals.
   Use fresh binder names to keep theorem sharing in the exporter
   from replacing an X with an existing library proof. *)
do_list
  (fun (name,tm) -> holtrace_nameonethm(name,prove(tm,CHEAT_TAC)))
  ["REQUEST_REAL_ADD_SYM",`!asked_x asked_y:real. asked_x + asked_y = asked_y + asked_x`;
   "REQUEST_REAL_ADD_LID",`!asked_x:real. &0 + asked_x = asked_x`;
   "REQUEST_REAL_MUL_SYM",`!asked_x asked_y:real. asked_x * asked_y = asked_y * asked_x`;
   "REQUEST_REAL_ABS_POS",`!asked_x:real. &0 <= abs asked_x`];;
holtrace_stop();;
