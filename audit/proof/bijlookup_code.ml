(* Exact name lookup uses the same loop and branch offsets as the
   operator freshness guard. Check each reused specification against
   the new bytes. The two return paths have different meanings. *)
needs "../../proof/opfresh.ml";;
needs "../../proof/bijection_store.ml";;

let ht_bijlookup_mc = define_assert_from_elf "ht_bijlookup_mc" "../bijlookup.o"
  [0x48;0x85;0xc9;0x74;0x2f;0x48;0x39;0x72;0x08;0x75;0x1b;0x4c;
   0x8b;0x0a;0x49;0x89;0xf2;0x4d;0x85;0xd2;0x74;0x19;0x49;0xff;
   0xca;0x4e;0x0f;0xb6;0x1c;0x17;0x47;0x3a;0x1c;0x11;0x75;0x02;
   0xeb;0xeb;0x48;0x83;0xc2;0x20;0x48;0xff;0xc9;0xeb;0xd1;0x48;
   0x8b;0x42;0x18;0xc3;0x31;0xc0;0xc3];;

let HT_BIJLOOKUP_EXEC = X86_MK_EXEC_RULE ht_bijlookup_mc;;

let ht_bl_spec th = subst [`ht_bijlookup_mc`,`ht_opfresh_mc`] (concl th);;

let HT_BL_ZERO = prove
 (ht_bl_spec HT_OF_ZERO,
  REWRITE_TAC[ht_tlu_bytes;SOME_FLAGS] THEN GEN_TAC THEN X86_SIM_TAC HT_BIJLOOKUP_EXEC [1;2]);;

let HT_BL_CHAR = prove (ht_bl_spec HT_OF_CHAR,ht_tlu_char_tac HT_BIJLOOKUP_EXEC);;

let HT_BL_NAME = prove (ht_bl_spec HT_OF_NAME,ht_tlu_name_tac HT_BL_ZERO HT_BL_CHAR);;

let HT_BL_LATER = prove
 (ht_bl_spec HT_OF_LATER,
  REWRITE_TAC[ht_tlu_step;SOME_FLAGS;ADD1] THEN REPEAT GEN_TAC THEN
  X86_SIM_TAC HT_BIJLOOKUP_EXEC [1;2;3] THEN CONV_TAC WORD_RULE);;

let HT_BL_HEAD = prove (ht_bl_spec HT_OF_HEAD,ht_of_head_tac HT_BIJLOOKUP_EXEC);;

let HT_BL_BAD = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_bijlookup_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RCX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_tlu_ret`,
  REWRITE_TAC[ht_tlu_ret;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_BIJLOOKUP_EXEC (1--4));;

let HT_BL_FOUND = prove
 (`!pc stack ra p id. ensures x86
     (\s. bytes_loaded s (word pc) ht_bijlookup_mc /\ read RIP s = word(pc+47) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RDX s = p /\
          read (memory :> bytes64 (word_add p (word 24))) s = id)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = id)
     ht_tlu_ret`,
  REWRITE_TAC[ht_tlu_ret;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_BIJLOOKUP_EXEC [1;2]);;

let ht_bl_row = new_definition
 `ht_bl_row rs prior ds p s <=>
    ?name ty. MEM (name,ty) (ht_symbols ds) /\
      ht_bij_text rs name (read (memory :> bytes64 p) s)
        (read (memory :> bytes64 (word_add p (word 8))) s) s /\
      prior (val(read (memory :> bytes64 (word_add p (word 24))) s)) ty`;;

let ht_bl_table = new_recursive_definition num_RECURSION
 `(ht_bl_table rs prior ds p 0 s <=> T) /\
  (ht_bl_table rs prior ds p (SUC n) s <=>
     ht_bl_row rs prior ds p s /\ ht_bl_table rs prior ds (word_add p (word 32)) n s)`;;

let HT_BL_TABLE = prove
 (`!defs ds rs prior tms p s.
    ht_bij_store rs prior tms p defs s /\ (!d. MEM d defs ==> MEM d (FILTER ht_subset_entry ds)) ==>
    ht_bl_table rs prior ds p (2*LENGTH defs) s`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ht_bij_store;LENGTH;MULT_CLAUSES;ht_bl_table] THEN
  MAP_EVERY X_GEN_TAC [`d:ht_entry`;`defs:ht_entry list`] THEN DISCH_THEN(LABEL_TAC "tail") THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `d:ht_entry` (cases "ht_entry")) THEN
  REWRITE_TAC[ht_bij_row;MEM;ARITH_RULE `2+n = SUC(SUC n)`;ht_bl_table;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BIJ_SCHEMES o REWRITE_RULE[] o
    SPEC `HSubset a0 a1 a2 a3 a4 a5`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_bl_row] THEN MAP_EVERY EXISTS_TAC
      [`a2:string`;`Fun (domain (typeof a5)) (ht_tyapp a1 (MAP Tyvar a4))`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_bl_row;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN MAP_EVERY EXISTS_TAC
      [`a3:string`;`Fun (ht_tyapp a1 (MAP Tyvar a4)) (domain (typeof a5))`] THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "tail" MATCH_MP_TAC THEN EXISTS_TAC `tms:term list` THEN ASM_SIMP_TAC[]]);;

let HT_BL_STABLE = prove
 (`!n rs prior ds p s t.
    read memory t = read memory s /\ ht_bl_table rs prior ds p n s ==> ht_bl_table rs prior ds p n t`,
  INDUCT_TAC THEN REWRITE_TAC[ht_bl_table;ht_bl_row;ht_bij_text;ht_input;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`name:string`;`ty:type`] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `bs:byte list` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]]);;
