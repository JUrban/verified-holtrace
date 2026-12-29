(* The ordinary HOL Light proof supplies Candle's comparison string.
   This computation does not read the exported trace. *)
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "../../proof/frame.ml";;
needs "../../benchmark/candle/identity.ml";;

let ht_framer_identity file =
  let oc = open_out_bin file in
  output_string oc (ht_tm ht_frame_spec);
  close_out oc;;
