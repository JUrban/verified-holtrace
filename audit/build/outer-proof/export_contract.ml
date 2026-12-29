(* Combine both branch contracts for the export-enabled loop. *)
needs "../outer-proof/export_step.ml";;

let ht_ev_layout = new_definition
 `ht_ev_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids <=>
    let body = word_sub stack (word 24) in
    ht_ev_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids /\
    ht_ev_slash_place pc body layout classes pool base cap cells ends room limit
      (APPEND ht_ready_mc ht_ten_tail) lb lc lh ids /\
    ht_room_for (FST layout) (ht_slash_writes (word_sub body (word 8)) (FST layout) lb lc lh ids) a bs`;;

let ht_ev_run = new_definition
 `ht_ev_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids keep ns =
    let body = word_sub stack (word 24) in
    let ctx = FST layout in
    let sp = word_sub body (word 8) in
    ht_ev_restrict ctx (ht_slash_writes sp ctx lb lc lh ids)
      (ht_i_state pool pc body layout classes (ht_ic_areas sp ctx cells ends room limit pool)
        base cap cells ends room limit (APPEND ht_ready_mc ht_ten_tail)
        (ht_ev_save pc ctx lb lc lh ids keep ns))`;;

