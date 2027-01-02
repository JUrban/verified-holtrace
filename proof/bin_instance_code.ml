(* Build one instance. All matcher requests stay in the assembly image. *)
needs "../../proof/bin_build.ml";;
needs "../../proof/bin_walk.ml";;

let ht_bin_instance_mc = define_assert_from_elf "ht_bin_instance_mc" "../bin_instance.o"
 ([0x48;0x83;0xec;0x08;0x57;0x56;0x52;0x41;0x50;0x41;0x51;0xe8;
  0x5c;0x00;0x00;0x00;0x48;0x89;0xc1;0x48;0xc1;0xe9;0x20;0x74;
  0x4e;0x41;0x89;0xc0;0x4c;0x89;0x44;0x24;0x28;0x48;0x8b;0x7c;
  0x24;0x20;0x48;0x8b;0x74;0x24;0x18;0x48;0x8b;0x54;0x24;0x10;
  0x4c;0x8b;0x0c;0x24;0x4d;0x8b;0x49;0xf8;0xe8;0xd9;0x02;0x00;
  0x00;0x48;0x85;0xc0;0x74;0x25;0x48;0x8b;0x4c;0x24;0x28;0x81;
  0xc9;0x00;0x00;0x00;0x80;0x48;0x8b;0x7c;0x24;0x20;0x48;0x8b;
  0x74;0x24;0x18;0x48;0x8b;0x54;0x24;0x10;0x4c;0x8b;0x44;0x24;
  0x08;0x4c;0x8b;0x0c;0x24;0xeb;0xa4;0x48;0x83;0xc4;0x30;0xc3] @
  flat (map (map (dest_small_numeral o rand) o dest_list o rhs o concl)
    [ht_bin_build_mc;ht_bin_walk_mc]));;

let HT_BIN_INSTANCE_EXEC = X86_MK_EXEC_RULE ht_bin_instance_mc;;

let HT_BI_PARTS = prove
 (`!pc s. bytes_loaded s (word pc) ht_bin_instance_mc ==>
      bytes_loaded s (word(pc+108)) ht_bin_build_mc /\
      bytes_loaded s (word(pc+790)) ht_bin_walk_mc`,
  let body = mk_list(fst(chop_list 108 (dest_list(rhs(concl ht_bin_instance_mc)))),`:byte`) in
  let eq = prove(mk_eq(lhs(concl ht_bin_instance_mc),
     end_itlist (fun a b -> list_mk_comb(`APPEND:byte list->byte list->byte list`,[a;b]))
       (body::map (lhs o concl) [ht_bin_build_mc;ht_bin_walk_mc])),
    REWRITE_TAC[ht_bin_instance_mc;ht_bin_build_mc;ht_bin_walk_mc;APPEND]) in
  REWRITE_TAC[eq;bytes_loaded_append;GSYM WORD_ADD;
     fst HT_BIN_BUILD_EXEC;LENGTH;GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let ht_bi_rules =
  let sub n = subst [mk_small_numeral (8*n),`n:num`] `word_sub (s:int64) (word n)` in
  map (fun n -> WORD_RULE (mk_eq(subst [sub 6,`a:int64`;mk_small_numeral (8*n),`n:num`]
      `word_add (a:int64) (word n)`,if n=6 then `s:int64` else sub (6-n)))) (1--6)
  @ [WORD_RULE `word_sub (word_sub (s:int64) (word 48)) (word 8) = word_sub s (word 56)`;
     WORD_RULE `word_add (word_sub (s:int64) (word 56)) (word 8) = word_sub s (word 48)`;
     prove(`!j:int32. word_ushr (word_zx j:int64) 32 = word 0`,GEN_TAC THEN CONV_TAC WORD_BLAST);
     prove(`!j:int32. (word_zx j:int64 = word 0 <=> j = word 0)`,GEN_TAC THEN CONV_TAC WORD_BLAST);
     HT_BIN_PACK] @ ht_gg_stack_rules;;

let ht_bi_load k =
  let name = "s" ^ string_of_int k in
  X86_VERBOSE_STEP_TAC HT_BIN_INSTANCE_EXEC name THEN
  RULE_ASSUM_TAC(REWRITE_RULE ht_bi_rules) THEN
  W (fun (asl,_) ->
    let rows = filter (fun th -> is_eq (concl th) &&
      can (find_term ((=) `memory`)) (lhs(concl th))) (map snd asl) in
    RULE_ASSUM_TAC (fun th -> if mem th rows then th else REWRITE_RULE rows th)) THEN
  DISCARD_OLDSTATE_TAC name THEN CLARIFY_TAC;;

let ht_bi_start =
  REWRITE_TAC[fst HT_BIN_INSTANCE_EXEC;ht_gg_saved;ht_lf_header;C_ARGUMENTS;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ENSURES_INIT_TAC "s0";;

let ht_bi_step k =
  X86_STEPS_TAC HT_BIN_INSTANCE_EXEC [k] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_bi_rules);;

let ht_bi_saved = new_definition
 `ht_bi_saved (stack:int64) nodes nt ctx ctl work (s:x86state) <=>
     read (memory :> bytes64 (word_sub stack (word 16))) s = nodes /\
     read (memory :> bytes64 (word_sub stack (word 24))) s = nt /\
     read (memory :> bytes64 (word_sub stack (word 32))) s = ctx /\
     read (memory :> bytes64 (word_sub stack (word 40))) s = ctl /\
     read (memory :> bytes64 (word_sub stack (word 48))) s = work`;;

let ht_bi_finish = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC ht_bi_rules;;

let HT_BI_START = prove
 (`!pc stack nodes nt ctx i ctl work.
    nonoverlapping (word pc,LENGTH ht_bin_instance_mc) (word_sub stack (word 48),40)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_instance_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ C_ARGUMENTS [nodes;nt;ctx;i;ctl;work] s)
     (\s. read RIP s = word(pc+11) /\ read RSP s = word_sub stack (word 48) /\
          C_ARGUMENTS [nodes;nt;ctx;i;ctl;work] s /\ ht_bi_saved stack nodes nt ctx ctl work s)
     (MAYCHANGE [RIP;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 16));
                 memory :> bytes64 (word_sub stack (word 24));
                 memory :> bytes64 (word_sub stack (word 32));
                 memory :> bytes64 (word_sub stack (word 40));
                 memory :> bytes64 (word_sub stack (word 48))])`,
  REWRITE_TAC[ht_bi_saved] THEN ht_bi_start THEN EVERY(map ht_bi_step (1--6)) THEN ht_bi_finish);;

let HT_BI_CALL = prove
 (`!pc stack nodes nt ctx i ctl work.
    nonoverlapping (word pc,LENGTH ht_bin_instance_mc) (word_sub stack (word 56),8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_instance_mc /\ read RIP s = word(pc+11) /\
          read RSP s = word_sub stack (word 48) /\ C_ARGUMENTS [nodes;nt;ctx;i;ctl;work] s)
     (\s. read RIP s = word(pc+108) /\ read RSP s = word_sub stack (word 56) /\
          read (memory :> bytes64 (word_sub stack (word 56))) s = word(pc+16) /\
          C_ARGUMENTS [nodes;nt;ctx;i;ctl;work] s)
     (MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 56))])`,
  ht_bi_start THEN ht_bi_step 1 THEN ht_bi_finish);;

let HT_BI_DONE = prove
 (`!pc stack ra (j:int32).
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_instance_mc /\ read RIP s = word(pc+16) /\
          read RSP s = word_sub stack (word 48) /\ read RAX s = word_zx j /\
          read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word_zx j)
     (MAYCHANGE [RIP;RSP;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_bi_start THEN EVERY(map ht_bi_step (1--5)) THEN ht_bi_finish);;

let HT_BI_FAIL = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_instance_mc /\ read RIP s = word(pc+61) /\
          read RSP s = word_sub stack (word 48) /\ read RAX s = word 0 /\
          read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_bi_start THEN EVERY(map ht_bi_step (1--4)) THEN ht_bi_finish);;
