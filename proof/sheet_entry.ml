(* The ordinary calling convention must hold for ANY bytes written
   to scratch and the corresponding descriptor length. The caller
   need not know which rows the loop will copy, or even their count. *)
needs "../../proof/arena_layout.ml";;
needs "../../proof/sheet_code.ml";;

let ht_sheet_entry = new_definition
 `ht_sheet_entry pc ip r ra gs bs s <=>
    ?a b f. LENGTH bs < 2 EXP 64 /\
      nonoverlapping (b,LENGTH bs) (a,LENGTH bs) /\
      nonoverlapping (b,LENGTH bs) (word pc,89) /\
      nonoverlapping (b,LENGTH bs) (word_add f (word 40),8) /\
      nonoverlapping (word_add f (word 40),8) (word pc,89) /\
      bytes_loaded s (word pc) ht_sheet_mc /\ read RIP s = word pc /\
      read RBX s = a /\ read RDI s = f /\ read R14 s = word(LENGTH bs) /\
      read (memory :> bytes64 (word_add f (word 32))) s = b /\ ht_input s a bs /\
      (!u buf. (MAYCHANGE [RIP;R10;R11;R14;R15;RAX] ,, MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(b,LENGTH bs)] ,,
                MAYCHANGE [memory :> bytes64 (word_add f (word 40))]) s u /\
          read RIP u = word(pc + 89) /\ LENGTH buf <= LENGTH bs /\
          read (memory :> bytes64 (word_add f (word 40))) u = word(LENGTH buf) /\
          ht_input u b buf
          ==> ht_mapped_view (pc + 89) ip r ra gs bs buf u)`;;

let HT_SHEET_ENTRY = prove
 (`!pc ip r ra gs bs s. ht_sheet_entry pc ip r ra gs bs s ==>
     eventually x86 (ht_mapped_entry (pc + 89) ip r ra gs bs) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sheet_entry] THEN STRIP_TAC THEN
  MP_TAC (REWRITE_RULE[ensures]
    (SPECL [`bs:byte list`;`a:int64`;`b:int64`;`f:int64`;`pc:num`] HT_SHEET_CODE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (MP_TAC o SPEC `s:x86state`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (fun ev ->
    let args = snd(strip_comb(concl ev)) in
    MATCH_MP_TAC (MATCH_MP (SPECL [el 2 args;el 1 args;
      `ht_mapped_entry (pc + 89) ip r ra gs bs`] HT_SCALE_CONTINUE) ev)) THEN
  GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  REWRITE_TAC[ht_mapped_entry] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[HT_SHEET_LENGTH]);;
