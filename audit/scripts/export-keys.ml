  (* In the private exporter only. The constructors are disjoint, and the
     child IDs refer to the unmodified ordered stream of declarations. *)
  type term_key = Kvar of string * hol_type | Kconst of string * hol_type
                | Kcomb of int * int | Kabs of int * int

  external export_slot : term -> int = "ht_export_slot" [@@noalloc]
  let slot_terms = Array.make (1 lsl 20) some_constant
  let slot_ids = Array.make (1 lsl 20) (-1)
  let term2id = Hashtbl.create 16384

  let termid2compress id =
    compress (Dynarray.length id2term) id

  let rec term_id writing tm =
    let i = export_slot tm in
    if slot_terms.(i) == tm && slot_ids.(i) >= 0 then slot_ids.(i) else
    let key = match tm with
        Var(n,t) -> Kvar(n,t)
      | Const(n,t) -> Kconst(n,t)
      | Comb(f,x) -> let a = term_id writing f in Kcomb(a,term_id writing x)
      | Abs(v,b) -> let a = term_id writing v in Kabs(a,term_id writing b) in
    let id =
      try Hashtbl.find term2id key
      with Not_found ->
        if not writing then raise Not_found;
        let _,tyid = dedup_trace_type(type_of tm) in
        let t = typeid2compress tyid in
        (match key with
           Kvar(n,_) -> trace 'd' [t] n
         | Kconst(n,_) -> trace 'c' [t] n
         | Kcomb(a,b) -> trace 'e' [t;termid2compress a;termid2compress b] ""
         | Kabs(a,b) -> trace 'f' [t;termid2compress a;termid2compress b] "");
        let id = Dynarray.length id2term in
        Dynarray.add_last id2term tm;
        Hashtbl.add term2id key id;
        id in
    slot_terms.(i) <- tm;
    slot_ids.(i) <- id;
    id

  let term2compress tm = termid2compress (term_id false tm)

  let dedup_trace_term_core tm =
    let id = term_id true tm in Dynarray.get id2term id,id

  let thm_id th =
    let h,c = dest_thm th in
    Hashtbl.find thm2id (map (term_id false) (h@[c]))

  let knownthm th = try ignore(thm_id th); true with Not_found -> false
