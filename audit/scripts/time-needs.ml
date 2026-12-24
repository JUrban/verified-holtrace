(* Optional exclusive CPU timing. Delegate every load, including repeats,
   to HOL Light's original needs. Nested calls charge time to the child. *)
let needs =
  let original = needs and children = ref 0.0 in
  fun path ->
    let parent = !children and start = Sys.time() in
    children := 0.0;
    original path;
    let elapsed = Sys.time() -. start in
    let own = elapsed -. !children in
    children := parent +. elapsed;
    Printf.printf "HT_LOAD %.6f %s\n%!" own path;;
