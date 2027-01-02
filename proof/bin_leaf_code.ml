(* Free pattern leaf in a general match. The embedded copies are byte exact. *)
needs "../../proof/bin_exclude.ml";;
needs "../../proof/bin_match.ml";;
needs "../../proof/bin_alpha.ml";;

let ht_bin_leaf_mc = define_assert_from_elf "ht_bin_leaf_mc" "../bin_leaf.o"
 ([0x81;0xe2;0xff;0xff;0xff;0x07;0x81;0xe1;0xff;0xff;0xff;0x07;
  0x57;0x56;0x41;0x50;0x52;0x51;0x89;0xce;0x4c;0x89;0xc9;0x49;
  0x8b;0x50;0xf0;0xe8;0x73;0x00;0x00;0x00;0x48;0x85;0xc0;0x74;
  0x65;0x48;0x8b;0x44;0x24;0x10;0x48;0x8b;0x50;0xf8;0x4c;0x8b;
  0x48;0xf0;0x48;0x8b;0x7c;0x24;0x20;0x48;0x8b;0x74;0x24;0x18;
  0x48;0x8b;0x4c;0x24;0x08;0x4c;0x8b;0x04;0x24;0xe8;0x28;0x01;
  0x00;0x00;0x83;0xf8;0x02;0x75;0x3b;0x48;0x8b;0x44;0x24;0x10;
  0x4c;0x8b;0x58;0xf8;0x48;0x8b;0x4c;0x24;0x08;0x41;0x8b;0x53;
  0x18;0x41;0x39;0x94;0xcb;0x40;0x00;0x05;0x00;0x75;0x24;0x41;
  0x8b;0x94;0xcb;0x44;0x00;0x05;0x00;0x4c;0x8b;0x40;0xf0;0x48;
  0x8b;0x7c;0x24;0x20;0x48;0x8b;0x74;0x24;0x18;0x48;0x8b;0x0c;
  0x24;0xe8;0x63;0x02;0x00;0x00;0x48;0x83;0xc4;0x28;0xc3;0x31;
  0xc0;0xeb;0xf7] @
  flat (map (map (dest_small_numeral o rand) o dest_list o rhs o concl)
    [ht_bin_exclude_mc;ht_bin_match_mc;ht_bin_alpha_mc]));;

let HT_BIN_LEAF_EXEC = X86_MK_EXEC_RULE ht_bin_leaf_mc;;

let HT_LF_PARTS = prove
 (`!pc s. bytes_loaded s (word pc) ht_bin_leaf_mc ==>
      bytes_loaded s (word(pc+147)) ht_bin_exclude_mc /\
      bytes_loaded s (word(pc+370)) ht_bin_match_mc /\
      bytes_loaded s (word(pc+749)) ht_bin_alpha_mc`,
  let body = mk_list(fst(chop_list 147 (dest_list(rhs(concl ht_bin_leaf_mc)))),`:byte`) in
  let eq = prove(mk_eq(lhs(concl ht_bin_leaf_mc),
     end_itlist (fun a b -> list_mk_comb(`APPEND:byte list->byte list->byte list`,[a;b]))
       (body::map (lhs o concl) [ht_bin_exclude_mc;ht_bin_match_mc;ht_bin_alpha_mc])),
    REWRITE_TAC[ht_bin_leaf_mc;ht_bin_exclude_mc;ht_bin_match_mc;ht_bin_alpha_mc;APPEND]) in
  REWRITE_TAC[eq;bytes_loaded_append;GSYM WORD_ADD;fst HT_BIN_EXCLUDE_EXEC;
     fst HT_BIN_MATCH_EXEC;LENGTH;GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let ht_lf_header = new_definition
 `ht_lf_header base ctx work (s:x86state) <=>
     read (memory :> bytes64 (word_sub base (word 16))) s = work /\
     read (memory :> bytes64 (word_sub base (word 8))) s = ctx`;;

let ht_lf_saved = new_definition
 `ht_lf_saved stack nodes nt base (i:int32) (j:int32) (s:x86state) <=>
     read (memory :> bytes64 (word_sub stack (word 8))) s = nodes /\
     read (memory :> bytes64 (word_sub stack (word 16))) s = nt /\
     read (memory :> bytes64 (word_sub stack (word 24))) s = base /\
     read (memory :> bytes64 (word_sub stack (word 32))) s = word_zx i /\
     read (memory :> bytes64 (word_sub stack (word 40))) s = word_zx j`;;

let ht_lf_start =
  REWRITE_TAC[fst HT_BIN_LEAF_EXEC;ht_lf_saved;ht_lf_header;HT_MM_SLOT;
              C_ARGUMENTS;SOME_FLAGS;ADD_CLAUSES;ARITH_RULE `327744 + 4 = 327748`] THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ENSURES_INIT_TAC "s0";;

let ht_lf_steps l = X86_STEPS_TAC HT_BIN_LEAF_EXEC l;;

let ht_lf_rules =
  let sub n = subst [mk_small_numeral (8*n),`n:num`] `word_sub (s:int64) (word n)` in
  let addterm k n = mk_eq(subst [sub k,`a:int64`;mk_small_numeral (8*n),`n:num`]
                           `word_add (a:int64) (word n)`,if k=n then `s:int64` else sub (k-n)) in
  map (fun tm -> try WORD_RULE tm with Failure _ -> prove(tm,CONV_TAC WORD_BLAST)) (map (fun k -> mk_eq(subst [sub k,`a:int64`] `word_sub (a:int64) (word 8)`,sub(k+1)))
                      (1--5) @ map (addterm 5) (1--5) @ [addterm 6 1;
    `word_add (s:int64) (word 18446744073709551600) = word_sub s (word 16)`;
    `word_add (s:int64) (word 18446744073709551608) = word_sub s (word 8)`]) @ ht_seek_rules;;

let ht_lf_step k = ht_lf_steps [k] THEN RULE_ASSUM_TAC(REWRITE_RULE ht_lf_rules);;
let ht_lf_finish = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC ht_lf_rules;;

let HT_LF_RETURN = prove
 (`!pc stack ra r. ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_leaf_mc /\ read RIP s = word(pc+138) /\
          read RSP s = word_sub stack (word 40) /\ read RAX s = r /\
          read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = r)
     (MAYCHANGE [RIP;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  ht_lf_start THEN ht_lf_step 1 THEN ht_lf_step 2 THEN ht_lf_finish);;
