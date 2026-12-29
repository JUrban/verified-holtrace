(* The exact concatenation in the linked .ht_unary section. *)
needs "../../proof/claim_handler.ml";;

let ht_unary_code = new_definition
 `ht_unary_code = APPEND ht_drive_mc (APPEND ht_dispatch_mc
      (APPEND ht_fixed_mc (APPEND ht_claims_mc (APPEND ht_target_mc ht_unary_validator_mc))))`;;

let HT_UNARY_LENGTH = prove
 (`LENGTH ht_unary_code = 6877`,
  REWRITE_TAC[ht_unary_code;ht_unary_validator_mc;LENGTH_APPEND;
    fst HT_DRIVE_EXEC;fst HT_DISPATCH_EXEC;fst HT_FIXED_EXEC;fst HT_CLAIMS_EXEC;
    fst HT_TARGET_EXEC;fst HT_ASSUME_EXEC;fst HT_RB_EXEC;fst HT_DENY_EXEC] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let HT_UNARY_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) ht_unary_code <=>
          bytes_loaded s (word pc) ht_drive_mc /\
          bytes_loaded s (word(pc+229)) ht_dispatch_mc /\
          bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
          bytes_loaded s (word(pc+5422)) ht_claims_mc /\
          bytes_loaded s (word(pc+6054)) ht_target_mc /\
          bytes_loaded s (word(pc+6439)) ht_unary_validator_mc`,
  REWRITE_TAC[ht_unary_code;bytes_loaded_append;GSYM WORD_ADD;GSYM ADD_ASSOC;
    fst HT_DRIVE_EXEC;fst HT_DISPATCH_EXEC;fst HT_FIXED_EXEC;fst HT_CLAIMS_EXEC;
    fst HT_TARGET_EXEC] THEN CONV_TAC NUM_REDUCE_CONV);;

let ht_check_unary file =
  let leaves = [ht_drive_mc;ht_dispatch_mc;ht_fixed_mc;ht_claims_mc;ht_target_mc;
                ht_assume_mc;ht_rb_mc;ht_deny_mc] in
  let defs = ht_unary_code::ht_unary_validator_mc::leaves in
  let rec bytes t =
    if is_comb t then
      let f,args = strip_comb t in
      if f = `APPEND:byte list->byte list->byte list` && length args = 2
      then bytes(hd args) @ bytes(last args)
      else map (dest_small_numeral o rand) (dest_list t)
    else bytes(rhs(concl(find (fun th -> lhs(concl th) = t && hyp th = []) defs))) in
  let expected = bytes `ht_unary_code` in
  let ic = open_in_bin file in
  if in_channel_length ic <> length expected then failwith "unary code length";
  List.iteri (fun i b -> if input_byte ic <> b then
    failwith ("mismatched unary code byte " ^ string_of_int i)) expected;
  close_in ic;;

let ht_unary_layout = new_definition
 `ht_unary_layout a bs pc stack layout classes cells ends room limit <=>
    ht_queue_boot a bs layout pc stack classes (ht_proof_regions (FST layout) cells ends room limit) /\
    ht_proof_place layout pc stack cells ends room limit ht_unary_validator_mc /\
    ht_t_place pc (word_sub (word_sub stack (word 24)) (word 8)) layout classes ht_unary_validator_mc
      cells ends room limit`;;

let ht_unary_entry = new_definition
 `ht_unary_entry a bs pc stack ra b x y layout classes cells ends room limit s <=>
    bytes_loaded s (word pc) ht_unary_code /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = b /\ read R12 s = x /\ read R13 s = y /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RDX s = FST layout /\
    ht_input s a bs /\ ht_digits classes s /\ ht_shorts classes s /\ ht_blank layout classes s /\
    read (memory :> bytes64 (word_add (FST layout) (word 152))) s = word 0 /\
    read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word 0 /\
    room <= 2 EXP 61 /\ limit < 2 EXP 61 /\
    read (memory :> bytes64 (word_add (FST layout) (word 184))) s = cells /\
    read (memory :> bytes64 (word_add (FST layout) (word 192))) s = word room /\
    read (memory :> bytes64 (word_add (FST layout) (word 200))) s = ends /\
    read (memory :> bytes64 (word_add (FST layout) (word 208))) s = word limit /\
    read (memory :> bytes64 ends) s = word 0`;;

let HT_UNARY_CODE = prove
 (`!bs a pc stack ra b x y layout classes cells ends room limit.
    ht_unary_layout a bs pc stack layout classes cells ends room limit ==>
    hoare x86
      (ht_unary_entry a bs pc stack ra b x y layout classes cells ends room limit)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ht_beta_sequent /\
            ht_derives (FST ht_beta_sequent) (SND ht_beta_sequent)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_unary_layout] THEN DISCH_TAC THEN
  MP_TAC (SPEC_ALL HT_UNARY_SOUND) THEN ASM_REWRITE_TAC[hoare] THEN
  DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN
  REWRITE_TAC[ht_unary_entry;HT_UNARY_BYTES] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ht_drive_begin;ht_static;ht_claims_blank]);;
