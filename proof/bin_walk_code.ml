(* A retry restarts from the original pair. It keeps the updated book. *)
needs "../../proof/bin_general.ml";;

let ht_bin_walk_mc = define_assert_from_elf "ht_bin_walk_mc" "../bin_walk.o"
 ([0x57;0x56;0x51;0x41;0x50;0x41;0x51;0x4d;0x8b;0x49;0xf0;0xe8;
  0x22;0x00;0x00;0x00;0x41;0x59;0x41;0x58;0x59;0x5e;0x5f;0x83;
  0xf8;0x02;0x75;0x15;0x48;0x89;0xca;0x4c;0x89;0xc1;0x4d;0x89;
  0xc8;0x4d;0x8b;0x49;0xf8;0x4d;0x8b;0x09;0xe9;0x7c;0x01;0x00;
  0x00;0xc3] @
  flat (map (map (dest_small_numeral o rand) o dest_list o rhs o concl)
    [ht_bin_match_mc;ht_bin_general_mc]));;

let HT_BIN_WALK_EXEC = X86_MK_EXEC_RULE ht_bin_walk_mc;;

let HT_BW_PARTS = prove
 (`!pc s. bytes_loaded s (word pc) ht_bin_walk_mc ==>
      bytes_loaded s (word(pc+50)) ht_bin_match_mc /\
      bytes_loaded s (word(pc+429)) ht_bin_general_mc`,
  let body = mk_list(fst(chop_list 50 (dest_list(rhs(concl ht_bin_walk_mc)))),`:byte`) in
  let eq = prove(mk_eq(lhs(concl ht_bin_walk_mc),
     end_itlist (fun a b -> list_mk_comb(`APPEND:byte list->byte list->byte list`,[a;b]))
       (body::map (lhs o concl) [ht_bin_match_mc;ht_bin_general_mc])),
    REWRITE_TAC[ht_bin_walk_mc;ht_bin_match_mc;ht_bin_general_mc;APPEND]) in
  REWRITE_TAC[eq;bytes_loaded_append;GSYM WORD_ADD;
     fst HT_BIN_MATCH_EXEC;LENGTH;GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let ht_bw_load k =
  let name = "s" ^ string_of_int k in
  X86_VERBOSE_STEP_TAC HT_BIN_WALK_EXEC name THEN
  RULE_ASSUM_TAC(REWRITE_RULE ht_gg_stack_rules) THEN
  W (fun (asl,_) ->
    let rows = filter (fun th -> is_eq (concl th) &&
      can (find_term ((=) `memory`)) (lhs(concl th))) (map snd asl) in
    RULE_ASSUM_TAC (fun th -> if mem th rows then th else REWRITE_RULE rows th)) THEN
  DISCARD_OLDSTATE_TAC name THEN CLARIFY_TAC;;

let ht_bw_start =
  REWRITE_TAC[fst HT_BIN_WALK_EXEC;ht_gg_saved;ht_lf_header;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ENSURES_INIT_TAC "s0";;

let ht_bw_step k =
  X86_STEPS_TAC HT_BIN_WALK_EXEC [k] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_gg_stack_rules);;

let HT_BW_CALL = prove
 (`!pc stack nodes nt ctx i j base work.
    nonoverlapping (word pc,LENGTH ht_bin_walk_mc) (word_sub stack (word 48),48) /\
    nonoverlapping (word_sub base (word 16),16) (word_sub stack (word 48),48)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_walk_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ C_ARGUMENTS [nodes;nt;ctx;i;j;base] s /\
          read (memory :> bytes64 (word_sub base (word 16))) s = work)
     (\s. read RIP s = word(pc+50) /\ read RSP s = word_sub stack (word 48) /\
          C_ARGUMENTS [nodes;nt;ctx;i;j;work] s /\
          read (memory :> bytes64 (word_sub stack (word 48))) s = word(pc+16) /\
          ht_gg_saved stack nodes nt i j base s)
     (MAYCHANGE [RIP;RSP;R9] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                 memory :> bytes64 (word_sub stack (word 16));
                 memory :> bytes64 (word_sub stack (word 24));
                 memory :> bytes64 (word_sub stack (word 32));
                 memory :> bytes64 (word_sub stack (word 40));
                 memory :> bytes64 (word_sub stack (word 48))])`,
  ht_bw_start THEN EVERY(map ht_bw_step (1--5)) THEN ht_bw_load 6 THEN ht_bw_step 7 THEN
  ht_lf_finish);;

let HT_BW_DIRECT = prove
 (`!pc stack ra nodes nt i j base r. r = word 0 \/ r = word 1 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_walk_mc /\ read RIP s = word(pc+16) /\
          read RSP s = word_sub stack (word 40) /\ read RAX s = r /\
          ht_gg_saved stack nodes nt i j base s /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = r)
     (MAYCHANGE [RIP;RSP;RDI;RSI;RCX;R8;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  ht_bw_start THEN EVERY(map ht_bw_step (1--8)) THEN ht_lf_finish);;

let HT_BW_AGAIN = prove
 (`!pc stack nodes nt i j base ctx active.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_walk_mc /\ read RIP s = word(pc+16) /\
          read RSP s = word_sub stack (word 40) /\ read RAX s = word 2 /\
          ht_gg_saved stack nodes nt i j base s /\
          read (memory :> bytes64 (word_sub base (word 8))) s = ctx /\
          read (memory :> bytes64 ctx) s = active)
     (\s. read RIP s = word(pc+429) /\ read RSP s = stack /\
          C_ARGUMENTS [nodes;nt;i;j;base;active] s)
     (MAYCHANGE [RIP;RSP;RDI;RSI;RCX;RDX;R8;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_bw_start THEN EVERY(map ht_bw_step (1--10)) THEN ht_bw_load 11 THEN
  ht_bw_step 12 THEN ht_bw_step 13 THEN ht_lf_finish);;

let HT_BW_CALL_KEEP = ht_bin_preserve_rule HT_BW_CALL `[(word_sub stack (word 48):int64,48)]`;;
let HT_BW_DIRECT_KEEP = ht_bin_preserve_rule HT_BW_DIRECT `[]:(int64#num)list`;;
let HT_BW_AGAIN_KEEP = ht_bin_preserve_rule HT_BW_AGAIN `[]:(int64#num)list`;;
