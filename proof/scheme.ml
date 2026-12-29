(* Instance checking. Equal roots use the identity substitution.
   Equal proper subtrees must still contribute all their bindings. *)
needs "../../proof/ttype.ml";;

let ht_scheme_mc = define_assert_from_elf "ht_scheme_mc" "../scheme.o"
 ([0x48;0x39;0xf2;0x0f;0x84;0x1d;0x01;0x00;0x00;0x4c;0x8d;0xbc;
   0x24;0x00;0x40;0xff;0xff;0x45;0x31;0xf6;0x31;0xc9;0xbd;0x00;
   0x00;0x00;0x01;0x48;0x83;0xed;0x01;0x0f;0x82;0xfe;0x00;0x00;
   0x00;0x48;0x8d;0x46;0xff;0x48;0xc1;0xe0;0x04;0x4c;0x8b;0x04;
   0x07;0x48;0x8d;0x42;0xff;0x48;0xc1;0xe0;0x04;0x4c;0x8b;0x0c;
   0x07;0x4c;0x89;0xc0;0x48;0xc1;0xe8;0x3e;0x0f;0x84;0xb6;0x00;
   0x00;0x00;0x49;0x83;0xf9;0x01;0x0f;0x84;0xcf;0x00;0x00;0x00;
   0x48;0xff;0xc8;0x74;0x59;0x4c;0x89;0xc8;0x48;0xc1;0xe8;0x3e;
   0x48;0x83;0xf8;0x02;0x0f;0x85;0xb9;0x00;0x00;0x00;0x49;0x81;
   0xfe;0x00;0x0c;0x00;0x00;0x0f;0x83;0xac;0x00;0x00;0x00;0x4c;
   0x89;0xc6;0x4c;0x89;0xca;0x49;0xc1;0xe8;0x1f;0x49;0xc1;0xe9;
   0x1f;0x41;0x81;0xe0;0xff;0xff;0xff;0x7f;0x41;0x81;0xe1;0xff;
   0xff;0xff;0x7f;0x49;0xc1;0xe0;0x1f;0x4d;0x01;0xc8;0x4f;0x89;
   0x04;0xf7;0x49;0xff;0xc6;0x81;0xe6;0xff;0xff;0xff;0x7f;0x81;
   0xe2;0xff;0xff;0xff;0x7f;0xe9;0x69;0xff;0xff;0xff;0x48;0x8d;
   0x84;0x24;0x00;0xa0;0xff;0xff;0x49;0x89;0xcb;0x4d;0x85;0xdb;
   0x74;0x18;0x4c;0x8b;0x00;0x4d;0x89;0xc1;0x49;0xc1;0xe8;0x1f;
   0x49;0x39;0xf0;0x74;0x21;0x48;0x83;0xc0;0x08;0x49;0xff;0xcb;
   0xeb;0xe3;0x48;0x81;0xf9;0x00;0x0c;0x00;0x00;0x73;0x40;0x48;
   0xc1;0xe6;0x1f;0x48;0x01;0xd6;0x48;0x89;0x30;0x48;0xff;0xc1;
   0xeb;0x13;0x41;0x81;0xe1;0xff;0xff;0xff;0x7f;0x49;0x39;0xd1;
   0x75;0x25;0xeb;0x05;0x48;0x39;0xf2;0x75;0x1e;0x4d;0x85;0xf6;
   0x74;0x1c;0x49;0xff;0xce;0x4b;0x8b;0x34;0xf7;0x48;0x89;0xf2;
   0x48;0xc1;0xee;0x1f;0x81;0xe2;0xff;0xff;0xff;0x7f;0xe9;0xf8;
   0xfe;0xff;0xff;0x31;0xc0;0xc3;0xb8;0x01;0x00;0x00;0x00;0xc3]);;

let HT_SCHEME_EXEC = X86_MK_EXEC_RULE ht_scheme_mc;;

let ht_poly_branch test n =
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;VAL_EQ_0;HT_MERGE_ZX]) THEN
  ASM_CASES_TAC test THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_SCHEME_EXEC [n];;

let ht_poly_ro = new_definition
 `ht_poly_ro = MAYCHANGE [RIP;RAX;R8;R9;R11] ,,
             MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_poly_saved = new_definition
 `ht_poly_saved s t <=>
    read RSP t = read RSP s /\ read RDI t = read RDI s /\
    read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R15 t = read R15 s /\ read R14 t = read R14 s /\ read RCX t = read RCX s /\
    read RSI t = read RSI s /\ read RDX t = read RDX s /\
    read RBP t = read RBP s /\ read memory t = read memory s`;;

let HT_POLY_SAVE = prove
 (`!s t. ht_poly_ro s t ==> ht_poly_saved s t`,
  REWRITE_TAC[ht_poly_ro;ht_poly_saved] THEN HT_READ_FRAME_TAC);;

let HT_POLY_SAVE_TRANS = prove
 (`!s t u. ht_poly_saved s t /\ ht_poly_saved t u ==> ht_poly_saved s u`,
  REWRITE_TAC[ht_poly_saved] THEN SIMP_TAC[MESON[] `a /\ b ==> c <=> a ==> b ==> c`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let ht_poly_go = new_definition
 `ht_poly_go pc k a b s <=>
    read RIP s = word(pc+k) /\ read RSI s = a /\ read RDX s = b`;;

(* Machine RBP after a nonzero visit. The long declaration profile
   compares without subtracting. Termination uses a separate HOL measure. *)
let ht_decl_after = new_definition
 `ht_decl_after (fuel:int64) = word_sub fuel (word 1)`;;

let ht_poly_route_spec =
 `!pc tb a b x y d fuel stack n.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scheme_mc /\ ht_poly_go pc 27 a b s /\
          read RDI s = tb /\ read R14 s = d /\ read RBP s = fuel /\
          read RSP s = stack /\ read RCX s = n /\
          read (memory :> bytes64 (ht_key_addr tb a)) s = x /\
          read (memory :> bytes64 (ht_key_addr tb b)) s = y)
     (\s. if fuel = word 0 then read RIP s = word(pc+291)
          else read RBP s = ht_decl_after fuel /\
            (if word_ushr x 62 = word 0 then read RIP s = word(pc + (if a = b then 261 else 291))
             else if y = word 1 then read RIP s = word(pc+291)
             else if word_ushr x 62 = word 1 then read RIP s = word(pc+189) /\
                  read RAX s = word_sub stack (word 24576) /\ read R11 s = n
             else if word_ushr y 62 = word 2 /\ val d < 3072 then
                  read RIP s = word(pc+119) /\ read R8 s = x /\ read R9 s = y
             else read RIP s = word(pc+291)))
     (ht_poly_ro ,, MAYCHANGE [RBP])`;;

let HT_POLY_ROUTE = prove
 (ht_poly_route_spec,
  REWRITE_TAC[ht_decl_after;ht_poly_go;ht_poly_ro;SOME_FLAGS;ht_key_addr] THEN REPEAT GEN_TAC THEN
  let done_tac = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CONV_RULE WORD_REDUCE_CONV (WORD_RULE
    `word_sub a (word 1):int64 = word_add a (word_neg (word 1))`)] in
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_SCHEME_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_1;ARITH_RULE `a < 1 <=> a = 0`;VAL_EQ_0]) THEN
  ht_poly_branch `fuel:int64 = word 0` 2 THENL [done_tac;ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[CONV_RULE WORD_REDUCE_CONV (WORD_RULE
    `word_sub a (word 1):int64 = word_add a (word_neg (word 1))`)]) THEN
  X86_STEPS_TAC HT_SCHEME_EXEC (3--10) THEN
  ht_poly_branch `word_ushr (x:int64) 62 = word 0` 11 THENL
   [X86_STEPS_TAC HT_SCHEME_EXEC [12] THEN ht_poly_branch `b:int64 = a` 13 THEN
    done_tac THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_SCHEME_EXEC [12] THEN
  ht_poly_branch `y:int64 = word 1` 13 THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_SCHEME_EXEC [14] THEN
  ht_poly_branch `word_ushr (x:int64) 62 = word 1` 15 THENL
   [X86_STEPS_TAC HT_SCHEME_EXEC [16;17] THEN done_tac THEN REWRITE_TAC[WORD_RULE `word_sub a b:int64 = word_add a (word_neg b)`] THEN CONV_TAC WORD_REDUCE_CONV;ALL_TAC] THEN
  X86_STEPS_TAC HT_SCHEME_EXEC (16--18) THEN
  ht_poly_branch `word_ushr (y:int64) 62 = word 2` 19 THENL [ALL_TAC;done_tac] THEN
  X86_STEPS_TAC HT_SCHEME_EXEC [20] THEN
  ht_poly_branch `val(d:int64) < 3072` 21 THEN done_tac);;
