(* Register arguments for the four arrow calls in an A installation. *)
needs "../../proof/tyfun.ml";;

let ht_ascheme_mc = define_assert_from_elf "ht_ascheme_mc" "../ascheme.o"
 ([0x48;0x89;0xc1;0x4c;0x89;0xd8;0x49;0x89;0xcb;0xe8;0x34;0x00;
   0x00;0x00;0x48;0x85;0xc0;0x74;0x2e;0x4c;0x89;0xf1;0xe8;0x27;
   0x00;0x00;0x00;0x48;0x85;0xc0;0x74;0x21;0x49;0x89;0xc6;0x4c;
   0x89;0xf9;0xe8;0x17;0x00;0x00;0x00;0x48;0x85;0xc0;0x74;0x11;
   0x48;0x89;0xc1;0x4c;0x89;0xf8;0x49;0x89;0xcf;0x4c;0x89;0xf1;
   0xe8;0x01;0x00;0x00;0x00;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tyfun_mc))));;

let HT_ASCHEME_EXEC = X86_MK_EXEC_RULE ht_ascheme_mc;;
let HT_ASCHEME_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_ascheme_mc ht_tyfun_mc 66;;

let ht_asc_regs = new_definition
 `ht_asc_regs pc stack off x0 z l r s <=>
    bytes_loaded s (word pc) ht_ascheme_mc /\ read RIP s = word(pc+off) /\ read RSP s = stack /\
    read RAX s = x0 /\ read R11 s = z /\ read R14 s = l /\ read R15 s = r`;;

let ht_asc_push = new_definition
 `ht_asc_push stack =
    MAYCHANGE [RIP;RSP;RAX;R11;RCX;R14;R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let ht_asc_move = new_definition
 `ht_asc_move pc stack off x0 z l r next i j z' l' r' <=>
    ensures x86
     (ht_asc_regs pc stack off x0 z l r)
     (\s. bytes_loaded s (word pc) ht_ascheme_mc /\
          read RIP s = word(pc+66) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+next) /\
          read RCX s = i /\ read RAX s = j /\ read R11 s = z' /\ read R14 s = l' /\ read R15 s = r')
     (ht_asc_push stack)`;;

let ht_asc_move_tac n =
  REWRITE_TAC[ht_asc_move;REWRITE_RULE[ETA_AX] (ABS `s:x86state` (SPEC_ALL ht_asc_regs));
              ht_asc_push;SOME_FLAGS;ADD_CLAUSES;GSYM VAL_EQ_0] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X86_SIM_TAC HT_ASCHEME_EXEC (1--n);;

let HT_ASC_FIRST = prove
 (`!pc stack x0 z l r. nonoverlapping (word pc,196) (word_sub stack (word 8),8) ==>
    ht_asc_move pc stack 0 x0 z l r 14 x0 z x0 l r`,ht_asc_move_tac 4);;

let HT_ASC_SECOND = prove
 (`!pc stack x0 z l r. nonoverlapping (word pc,196) (word_sub stack (word 8),8) /\ ~(x0 = word 0) ==>
    ht_asc_move pc stack 14 x0 z l r 27 l x0 z l r`,ht_asc_move_tac 4);;

let HT_ASC_THIRD = prove
 (`!pc stack x0 z l r. nonoverlapping (word pc,196) (word_sub stack (word 8),8) /\ ~(x0 = word 0) ==>
    ht_asc_move pc stack 27 x0 z l r 43 r x0 z x0 r`,ht_asc_move_tac 5);;

let HT_ASC_FOURTH = prove
 (`!pc stack x0 z l r. nonoverlapping (word pc,196) (word_sub stack (word 8),8) /\ ~(x0 = word 0) ==>
    ht_asc_move pc stack 43 x0 z l r 65 l r z l x0`,ht_asc_move_tac 7);;

let ht_asc_exit = new_definition
 `ht_asc_exit = MAYCHANGE [RIP;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_ASC_BAD = prove
 (`!pc stack ra off. off = 14 \/ off = 27 \/ off = 43 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ascheme_mc /\ read RIP s = word(pc+off) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8))
     ht_asc_exit`,
  REWRITE_TAC[ht_asc_exit;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN X86_SIM_TAC HT_ASCHEME_EXEC (1--3));;

let HT_ASC_RET = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_ascheme_mc /\ read RIP s = word(pc+65) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8))
     ht_asc_exit`,
  REWRITE_TAC[ht_asc_exit;SOME_FLAGS] THEN REPEAT GEN_TAC THEN X86_SIM_TAC HT_ASCHEME_EXEC [1]);;
