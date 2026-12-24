(* Separate process for the export gate and the supplied goal slot. *)
needs "x86/proofs/base.ml";;
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "../../proof/set_stream_examples.ml";;
needs "../../proof/direct.ml";;
needs "../spec-proof/specified_semantic.ml";;
