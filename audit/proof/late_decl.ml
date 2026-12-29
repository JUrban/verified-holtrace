(* A fast application starts immediately after the store. Other
   declaration calls skip the slash handler first. *)
needs "../../proof/typed_import.ml";;

let ht_late_decl_call = new_definition
 `ht_late_decl_call a xs k pc stack ctx ret s <=>
     bytes_loaded s (word pc) ht_drive_mc /\
     read RIP s = word(pc + (if k = 101 then 229 else 14603)) /\ read RSP s = word_sub stack (word 8) /\
     read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+ret) /\
     read RBX s = ctx /\ read RCX s = ctx /\ read RDX s = word k /\
     read RDI s = a /\ read RSI s = word(LENGTH xs) /\ ht_input s a xs`;;

let ht_late_decl_route = new_recursive_definition option_RECURSION
 `(ht_late_decl_route a pc stack ctx NONE s <=> ht_drive_out pc stack (word 0) s) /\
  (ht_late_decl_route a pc stack ctx (SOME(p:byte#byte list#byte list)) s <=>
     ht_late_decl_call (word_add a (word 1)) (FST(SND p)) (val(FST p)) pc stack ctx 54 s /\
     read R12 s = word_add a (word(2 + LENGTH(FST(SND p)))) /\
     read R13 s = word(LENGTH(SND(SND p))) /\
     ht_input s (word_add a (word(2 + LENGTH(FST(SND p))))) (SND(SND p)))`;;

let HT_LATE_DECL_GATE = prove
 (`!pc k. k < 256 ==>
    ensures x86
     (\s. bytes_loaded s (word(pc+14603)) ht_exportgate_mc /\
          read RIP s = word(pc + (if k = 101 then 229 else 14603)) /\ read RDX s = word k)
     (\s. read RIP s = (if k = 47 then word(pc+14613) else word(pc+229)))
     (MAYCHANGE [RIP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `k = 101` THENL
   [ASM_REWRITE_TAC[ARITH;SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN MONOTONE_MAYCHANGE_TAC;
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_EXPORT_GATE THEN ASM_REWRITE_TAC[]]);;
