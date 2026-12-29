  (* The only full OCaml term keys retained by the index are leaves.
     Application and abstraction have distinct tags in the numeric table. *)
  module Leaves = Hashtbl.Make(struct
    type t = term
    let equal = (=)
    let hash x = Hashtbl.hash_param 64 256 x
  end)
  let leaves = Leaves.create 16384
  external export_slot : term -> int = "ht_export_slot" [@@noalloc]
  external pair_key : int -> int -> int -> int -> int = "ht_pair"
  external sequent_key : int list -> int -> int = "ht_sequent"
  let slot_terms = Array.make (1 lsl 20) some_constant
  let slot_ids = Array.make (1 lsl 20) (-1)

  let termid2compress id = compress !id2term id

  let rec term_id writing tm =
    let i = export_slot tm in
    if slot_terms.(i) == tm && slot_ids.(i) >= 0 then slot_ids.(i) else
    let id = match tm with
      | Var(n,ty) | Const(n,ty) ->
        (try Leaves.find leaves tm with Not_found ->
           if not writing then raise Not_found;
           let _,t = dedup_trace_type ty in
           trace (if is_var tm then 'd' else 'c') [typeid2compress t] n;
           let id = !id2term in
           incr id2term; Leaves.add leaves tm id; id)
      | Comb(f,x) | Abs(f,x) ->
        let a = term_id writing f in
        let b = term_id writing x in
        let tag = if is_comb tm then 0 else 1 in
        let id = pair_key tag a b (if writing then !id2term else -1) in
        if id < 0 then raise Not_found;
        if id = !id2term then begin
          let _,t = dedup_trace_type(type_of tm) in
          trace (if tag = 0 then 'e' else 'f')
            [typeid2compress t;termid2compress a;termid2compress b] "";
          incr id2term
        end;
        id in
    slot_terms.(i) <- tm; slot_ids.(i) <- id; id

  let term2compress tm = termid2compress (term_id false tm)
  let dedup_trace_term_core tm = tm,term_id true tm

  let thm_id th =
    let h,c = dest_thm th in
    let id = sequent_key (map (term_id false) (h@[c])) (-1) in
    if id < 0 then raise Not_found else id

  let knownthm th = try ignore(thm_id th); true with Not_found -> false
