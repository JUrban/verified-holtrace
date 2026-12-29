(* Separate process for the extension driver and its two internal
   entry points. Run scripts/export-modules.py --opaque first. *)
needs "x86/proofs/base.ml";;
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "../../proof/set_stream_examples.ml";;
needs "../../proof/direct.ml";;
needs "../outer-proof/specified_code.ml";;
needs "../outer-proof/opaque_post_state.ml";;
needs "../outer-proof/opaque_origin.ml";;
needs "../../proof/core_history.ml";;
