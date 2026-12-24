(* The caller supplies one set of engine vectors. The VM descriptor
   array after its first slot is output, including the location of
   scratch and the input count. No old values there are read. *)
needs "../../proof/sheet_entry.ml";;
needs "../../proof/deck.ml";;

let ht_deck_entry = new_definition
 `ht_deck_entry pc ip r ra gs bs s <=>
    ?a total f cfg g e c i src rows.
      ht_deck_space pc f cfg src (LENGTH rows) /\
      bytes_loaded s (word pc) ht_deck_mc /\ read RIP s = word pc /\
      read RBX s = a /\ read R14 s = word(LENGTH bs) /\ read R12 s = total /\
      read RDI s = f /\ read RBP s = cfg /\
      ht_deck_source cfg g e c i src (LENGTH rows) s /\
      ht_input s src (ht_deck_bytes rows) /\
      (!u. (MAYCHANGE [RIP;R10;R11;RAX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
             MAYCHANGE [memory :> bytes(word_add f (word 16),96 + 16 * LENGTH rows)]) s u /\
           ht_deck_post pc f a (word(LENGTH bs)) total g e c i rows u
           ==> ht_sheet_entry (pc + 173) ip r ra gs bs u)`;;

let HT_DECK_ENTRY = prove
 (`!pc ip r ra gs bs s. ht_deck_entry pc ip r ra gs bs s ==>
     eventually x86 (ht_mapped_entry ((pc + 173) + 183) ip r ra gs bs) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_deck_entry] THEN STRIP_TAC THEN
  MP_TAC (REWRITE_RULE[ensures] (SPECL
    [`a:int64`;`word(LENGTH(bs:byte list)):int64`;`total:int64`;`f:int64`;`cfg:int64`;
     `g:int64#int64`;`e:int64#int64`;`c:int64#int64`;`i:int64#int64`;`src:int64`;
     `rows:(int64#int64)list`;`pc:num`] HT_DECK_CODE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (MP_TAC o SPEC `s:x86state`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (fun ev ->
    let args = snd(strip_comb(concl ev)) in
    MATCH_MP_TAC (MATCH_MP (SPECL [el 2 args;el 1 args;
      `ht_mapped_entry ((pc + 173) + 183) ip r ra gs bs`] HT_SCALE_CONTINUE) ev)) THEN
  GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_SHEET_ENTRY THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
