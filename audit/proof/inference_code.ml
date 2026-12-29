(* The inference executable extends the cached driver by prefixing
   independently verified rule checks. *)
needs "../../proof/cached_code.ml";;
needs "../../proof/eqmp.ml";;

let HT_ADD_VALIDATOR = prove
 (`!head tail k. k < 256 /\ ht_cached_validator head k /\
    (!t. ~(word t:int64 = word k) ==> ht_skip_validator head t) /\
    (!t. t < 256 ==> ht_cached_validator tail t)
    ==> !t. t < 256 ==> ht_cached_validator (APPEND head tail) t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "skip") ASSUME_TAC))) THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `t:num = k` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_CACHED_EXTEND THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_CACHED_SKIP THEN ASM_SIMP_TAC[] THEN REMOVE_THEN "skip" MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `k < 256 ==> k < 2 EXP 64`]]);;

let ht_inference_tail = new_definition
 `ht_inference_tail = APPEND ht_eqmp_mc (APPEND ht_deduct_mc ht_cached_tail_mc)`;;

let HT_INFERENCE_TAIL = prove
 (`!k. k < 256 ==> ht_cached_validator ht_inference_tail k`,
  REWRITE_TAC[ht_inference_tail] THEN
  MATCH_MP_TAC (SPECL [`ht_eqmp_mc`;`APPEND ht_deduct_mc ht_cached_tail_mc`;`80`] HT_ADD_VALIDATOR) THEN
  REWRITE_TAC[ARITH;HT_EQMP_VALIDATOR;HT_EQMP_SKIP] THEN
  MATCH_MP_TAC (SPECL [`ht_deduct_mc`;`ht_cached_tail_mc`;`90`] HT_ADD_VALIDATOR) THEN
  REWRITE_TAC[ARITH;HT_DEDUCT_VALIDATOR;HT_DEDUCT_SKIP;HT_CACHED_TAIL]);;

let ht_inference_validator_mc = new_definition
 `ht_inference_validator_mc = APPEND ht_precache_mc ht_inference_tail`;;

let HT_INFERENCE_SOUND =
  GEN_ALL(REWRITE_RULE[GSYM ht_inference_validator_mc;HT_INFERENCE_TAIL]
    (INST [`APPEND ht_precache_mc ht_inference_tail`,`code:byte list`;
           `ht_inference_tail`,`tail:byte list`] (SPEC_ALL HT_CACHING_SOUND)));;

let ht_inference_code = new_definition
 `ht_inference_code = APPEND ht_drive_mc (APPEND ht_dispatch_mc
      (APPEND ht_fixed_mc (APPEND ht_claims_mc (APPEND ht_target_mc ht_inference_validator_mc))))`;;

let HT_INFERENCE_LENGTH = prove
 (`LENGTH ht_inference_code = 9211`,
  REWRITE_TAC[ht_inference_code;ht_inference_validator_mc;ht_inference_tail;ht_cached_tail_mc;ht_unary_validator_mc;
    ht_eqmp_mc;ht_deduct_mc;ht_eqmp_body;HT_MATCH_EQUATION_LENGTH;HT_SETS_LENGTH;
    fst HT_GUARDEQMP_EXEC;fst HT_GUARDDEDUCT_EXEC;fst HT_TRIPLE_EXEC;fst HT_ORIENT_EXEC;
    LENGTH_APPEND;fst HT_PRECACHE_EXEC;fst HT_REFL_EXEC;
    fst HT_DRIVE_EXEC;fst HT_DISPATCH_EXEC;fst HT_FIXED_EXEC;fst HT_CLAIMS_EXEC;
    fst HT_TARGET_EXEC;fst HT_ASSUME_EXEC;fst HT_RB_EXEC;fst HT_DENY_EXEC] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let HT_INFERENCE_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) ht_inference_code <=>
          bytes_loaded s (word pc) ht_drive_mc /\
          bytes_loaded s (word(pc+229)) ht_dispatch_mc /\
          bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
          bytes_loaded s (word(pc+5422)) ht_claims_mc /\
          bytes_loaded s (word(pc+6054)) ht_target_mc /\
          bytes_loaded s (word(pc+6439)) ht_inference_validator_mc`,
  REWRITE_TAC[ht_inference_code;bytes_loaded_append;GSYM WORD_ADD;GSYM ADD_ASSOC;
    fst HT_DRIVE_EXEC;fst HT_DISPATCH_EXEC;fst HT_FIXED_EXEC;fst HT_CLAIMS_EXEC;
    fst HT_TARGET_EXEC] THEN CONV_TAC NUM_REDUCE_CONV);;

let ht_check_inference file =
  let leaves = [ht_drive_mc;ht_dispatch_mc;ht_fixed_mc;ht_claims_mc;ht_target_mc;
                ht_precache_mc;ht_refl_mc;ht_assume_mc;ht_rb_mc;ht_deny_mc;
                ht_guardeqmp_mc;ht_guarddeduct_mc;ht_triple_mc;ht_orient_mc;
                ht_equation_mc;ht_twice_mc;ht_setopen_mc;ht_unique_mc;ht_setpair_mc;ht_weave_mc] in
  let defs = ht_inference_code::ht_inference_validator_mc::ht_inference_tail::
    ht_eqmp_mc::ht_deduct_mc::ht_eqmp_body::ht_match_equation_mc::ht_sets_mc::
    ht_cached_tail_mc::ht_unary_validator_mc::leaves in
  let rec bytes t =
    if is_comb t then
      let f,args = strip_comb t in
      if f = `APPEND:byte list->byte list->byte list` && length args = 2
      then bytes(hd args) @ bytes(last args)
      else map (dest_small_numeral o rand) (dest_list t)
    else bytes(rhs(concl(find (fun th -> lhs(concl th) = t && hyp th = []) defs))) in
  let expected = bytes `ht_inference_code` in
  let ic = open_in_bin file in
  if in_channel_length ic <> length expected then failwith "inference code length";
  List.iteri (fun i b -> if input_byte ic <> b then
    failwith ("mismatched inference code byte " ^ string_of_int i)) expected;
  close_in ic;;

let ht_inference_layout = new_definition
 `ht_inference_layout a bs pc stack layout classes cells ends room limit pool <=>
    ht_caching_layout a bs pc stack layout classes cells ends room limit pool ht_inference_validator_mc`;;

let ht_inference_entry = new_definition
 `ht_inference_entry a bs pc stack ra b x y layout classes cells ends room limit pool s <=>
    bytes_loaded s (word pc) ht_inference_code /\ read RIP s = word pc /\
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
    read (memory :> bytes64 ends) s = word 0 /\ ht_projection_blank pool s`;;

let HT_INFERENCE_CODE = prove
 (`!bs a pc stack ra b x y layout classes cells ends room limit pool.
    ht_inference_layout a bs pc stack layout classes cells ends room limit pool ==>
    hoare x86
      (ht_inference_entry a bs pc stack ra b x y layout classes cells ends room limit pool)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ht_beta_sequent /\
            ht_derives (FST ht_beta_sequent) (SND ht_beta_sequent)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_inference_layout] THEN DISCH_TAC THEN
  MP_TAC (SPEC_ALL HT_INFERENCE_SOUND) THEN ASM_REWRITE_TAC[hoare] THEN
  DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN
  REWRITE_TAC[ht_inference_entry;HT_INFERENCE_BYTES] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ht_drive_begin;ht_static;ht_claims_blank]);;

