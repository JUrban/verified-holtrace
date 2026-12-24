(* Separate process for the alternate relative call in ht_drive_mc.
   scripts/export-modules.py selects and writes the dependent modules. *)
needs "x86/proofs/base.ml";;
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "../../proof/set_stream_examples.ml";;
needs "../../proof/direct.ml";;
needs "../exp-proof/export_semantic.ml";;
