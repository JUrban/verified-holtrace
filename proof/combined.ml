(* Namespace-only copies of Model/modelset and Model/semantics avoid two
   clashes with the x86 theory. See scripts/prove.sh. *)
needs "Library/card.ml";;
needs "../modelset.ml";;
needs "../semantics.ml";;

let HT_MACHINE_SEMANTIC = prove
 (`!bs a tbl pc stackpointer returnaddress. LENGTH bs < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_walk_mc /\
           read RIP s = word pc /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word 2] s /\
           ht_input s a bs /\ ht_table tbl ht_next s)
      (\s. read RIP s = returnaddress /\
           read RSP s = word_add stackpointer (word 8) /\
           (C_RETURN s = word 1 ==>
             (?rest ins. bs = APPEND ht_header rest /\ ht_decode ins rest /\
                         ht_run ins [] ([],ht_goal)) /\
             ([] |- ht_goal) /\ ([] |= ht_goal)))
      (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`,
  REPEAT STRIP_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = returnaddress /\
         read RSP s = word_add stackpointer (word 8) /\
         (C_RETURN s = word 1 ==>
          (?rest ins. bs = APPEND ht_header rest /\ ht_decode ins rest /\
                      ht_run ins [] ([],ht_goal)) /\ ([] |- ht_goal))` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MESON_TAC[HOL_IS_SOUND]; MATCH_MP_TAC HT_MACHINE THEN ASM_REWRITE_TAC[]]);;
