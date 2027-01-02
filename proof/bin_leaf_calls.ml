(* The five saved words are above the return slot of each nested call. *)
needs "../../proof/bin_leaf_code.ml";;

let ht_lf_load k =
  let name = "s" ^ string_of_int k in
  X86_VERBOSE_STEP_TAC HT_BIN_LEAF_EXEC name THEN
  RULE_ASSUM_TAC(REWRITE_RULE ht_lf_rules) THEN
  W (fun (asl,_) ->
    let rows = filter (fun th -> is_eq (concl th) &&
      can (find_term ((=) `memory`)) (lhs(concl th))) (map snd asl) in
    RULE_ASSUM_TAC (fun th -> if mem th rows then th else REWRITE_RULE rows th)) THEN
  DISCARD_OLDSTATE_TAC name THEN CLARIFY_TAC;;

let HT_LF_UNMARK = prove
 (`!pc (i:int32) (j:int32).
    val i < 134217728 /\ val j < 134217728 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_leaf_mc /\ read RIP s = word pc /\
          read RDX s = word_zx (ht_seek_mark i) /\ read RCX s = word_zx (ht_seek_mark j))
     (\s. read RIP s = word(pc+12) /\ read RDX s = word_zx i /\ read RCX s = word_zx j)
     (MAYCHANGE [RIP;RDX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_lf_start THEN ht_lf_steps [1;2] THEN ht_lf_finish THEN
  ASM_SIMP_TAC[GSYM ht_seek_low;HT_SEEK_MARK]);;

let HT_LF_EXCLUDE = prove
 (`!pc stack nodes nt base (i:int32) (j:int32) work used.
    nonoverlapping (word pc,LENGTH ht_bin_leaf_mc) (word_sub stack (word 48),48) /\
    nonoverlapping (word_sub base (word 16),16) (word_sub stack (word 48),48)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_leaf_mc /\ read RIP s = word(pc+12) /\
          read RSP s = stack /\ C_ARGUMENTS [nodes;nt;word_zx i;word_zx j;base;used] s /\
          read (memory :> bytes64 (word_sub base (word 16))) s = work)
     (\s. read RIP s = word(pc+147) /\ read RSP s = word_sub stack (word 48) /\
          C_ARGUMENTS [nodes;word_zx j;work;used;base] s /\
          read (memory :> bytes64 (word_sub stack (word 48))) s = word(pc+32) /\
          ht_lf_saved stack nodes nt base i j s)
     (MAYCHANGE [RIP;RSP;RSI;RDX;RCX] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                 memory :> bytes64 (word_sub stack (word 16));
                 memory :> bytes64 (word_sub stack (word 24));
                 memory :> bytes64 (word_sub stack (word 32));
                 memory :> bytes64 (word_sub stack (word 40));
                 memory :> bytes64 (word_sub stack (word 48))])`,
  ht_lf_start THEN EVERY(map ht_lf_step (1--7)) THEN ht_lf_load 8 THEN ht_lf_step 9 THEN ht_lf_finish);;

let HT_LF_MATCH = prove
 (`!pc stack nodes nt base (i:int32) (j:int32) ctx work.
    nonoverlapping (word pc,LENGTH ht_bin_leaf_mc) (word_sub stack (word 48),8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_leaf_mc /\ read RIP s = word(pc+32) /\
          read RSP s = word_sub stack (word 40) /\ read RAX s = word 1 /\
          ht_lf_header base ctx work s /\ ht_lf_saved stack nodes nt base i j s)
     (\s. read RIP s = word(pc+370) /\ read RSP s = word_sub stack (word 48) /\
          C_ARGUMENTS [nodes;nt;ctx;word_zx i;word_zx j;work] s /\
          read (memory :> bytes64 (word_sub stack (word 48))) s = word(pc+74))
     (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 48))])`,
  ht_lf_start THEN ht_lf_steps [1;2] THEN EVERY(map ht_lf_load (3--9)) THEN ht_lf_step 10 THEN ht_lf_finish);;

let HT_LF_ZERO = prove
 (`!pc stack. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_leaf_mc /\ read RIP s = word(pc+32) /\
          read RSP s = stack /\ read RAX s = word 0)
     (\s. read RIP s = word(pc+138) /\ read RSP s = stack /\ read RAX s = word 0)
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_lf_start THEN ht_lf_steps [1;2] THEN ht_lf_finish);;

let HT_LF_SUCCESS = prove
 (`!pc stack r. r = word 0 \/ r = word 1 ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_leaf_mc /\ read RIP s = word(pc+74) /\
          read RSP s = stack /\ read RAX s = r)
     (\s. read RIP s = word(pc+138) /\ read RSP s = stack /\ read RAX s = r)
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  ht_lf_start THEN ht_lf_steps [1;2] THEN ht_lf_finish);;

let HT_LF_RETRY = prove
 (`!pc stack nodes nt base (i:int32) (j:int32) ctx work st stamp value.
    nonoverlapping (word pc,LENGTH ht_bin_leaf_mc) (word_sub stack (word 48),8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_leaf_mc /\ read RIP s = word(pc+74) /\
          read RSP s = word_sub stack (word 40) /\ read RAX s = word 2 /\
          ht_lf_header base ctx work s /\ ht_lf_saved stack nodes nt base i j s /\
          read (memory :> bytes32 (word_add ctx (word 24))) s = st /\
          read (memory :> bytes32 (ht_mm_slot ctx i 0)) s = stamp /\
          read (memory :> bytes32 (ht_mm_slot ctx i 4)) s = value)
     (\s. if stamp = st then
            read RIP s = word(pc+749) /\ read RSP s = word_sub stack (word 48) /\
            C_ARGUMENTS [nodes;nt;word_zx value;word_zx j;work] s /\
            read (memory :> bytes64 (word_sub stack (word 48))) s = word(pc+138)
          else read RIP s = word(pc+138) /\ read RSP s = word_sub stack (word 40) /\
               read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R11] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 48))])`,
  ht_lf_start THEN ht_lf_steps [1;2] THEN EVERY(map ht_lf_load (3--7)) THEN
  ht_lf_step 8 THEN ht_seek_split `(stamp:int32) = st` THENL
   [EVERY(map ht_lf_load (9--13)) THEN ht_lf_step 14;ht_lf_steps [9;10]] THEN ht_lf_finish);;
