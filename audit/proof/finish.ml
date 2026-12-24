(* The continuation at the return address of either declaration handler. *)
needs "../../proof/emit.ml";;

let ht_finish_mc = define_assert_from_elf "ht_finish_mc" "../finish.o"
 ([0x48;0x83;0xc4;0x30;0x5e;0x48;0x8b;0x7c;0x24;0x08;0x4c;0x8b;
   0x44;0x24;0x20;0x48;0x8b;0x4c;0x24;0x38]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_emit_mc))));;

let HT_FINISH_EXEC = X86_MK_EXEC_RULE ht_finish_mc;;

let HT_FINISH = prove
 (`!names types nodes vs ts r base ws cap dc db heads pc stack ra.
     ht_entries (ht_reference types nodes) vs ws /\
     LENGTH ws < cap /\ cap <= 2 EXP 61 /\ LENGTH ts <= dc /\ dc < 2 EXP 31 /\
     nonoverlapping (word pc,LENGTH ht_finish_mc) (base,8 * cap) /\
     nonoverlapping (base,8 * cap) (db,16*dc) /\
     nonoverlapping (base,8 * cap) (heads,8*(2 EXP 28)) /\
     nonoverlapping (stack,8) (base,8 * cap)
     ==> ensures x86
       (\s. bytes_loaded s (word pc) ht_finish_mc /\
            read RIP s = word pc /\ read RSP s = word_sub stack (word 56) /\
            read (memory :> bytes64 stack) s = ra /\
            read (memory :> bytes64 (word_sub stack (word 8))) s = word(LENGTH ws) /\
            read (memory :> bytes64 (word_add stack (word 8))) s = base /\
            read (memory :> bytes64 (word_add stack (word 32))) s = word(LENGTH ts) /\
            read (memory :> bytes64 (word_add stack (word 56))) s = word cap /\
            ht_arena base ws s /\ ht_decl_post names types nodes ts r dc db heads s)
       (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
            ht_emit_post names types nodes vs ts r base cap dc db heads s)
       (MAYCHANGE [RIP;RSP;RAX;R9;RDI;RSI;R8;RCX] ,, MAYCHANGE SOME_FLAGS ,,
        MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes64 (word_add base (word(8 * LENGTH ws)))])`,
  REWRITE_TAC[fst HT_FINISH_EXEC;SOME_FLAGS;ht_arena] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ws:int64 list) <= cap` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `?id ty mem.
      read RAX s0 = id /\ read RDX s0 = ty /\ read memory s0 = mem`
    (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THENL [MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `ht_decl_post names types nodes ts r dc db heads s0` THEN
  ASM_REWRITE_TAC[ht_decl_post;ht_dictionary;HT_STORAGE;ht_heads;READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN(fun snap ->
  X86_STEPS_TAC HT_FINISH_EXEC [1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word_sub s (word 56)) (word 48):int64 = word_sub s (word 8)`]) THEN
  X86_STEPS_TAC HT_FINISH_EXEC [2] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_add (word_sub s (word 8)) (word 8):int64 = s`]) THEN
  X86_STEPS_TAC HT_FINISH_EXEC [3;4;5] THEN
  SUBGOAL_THEN `ht_decl_post names types nodes ts r dc db heads s5` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_decl_post;ht_dictionary;HT_STORAGE;ht_heads;READ_COMPONENT_COMPOSE] THEN ACCEPT_TAC snap;
    ALL_TAC]) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_finish_mc,HT_FINISH_EXEC,20,ht_emit_mc,REWRITE_RULE[ht_arena] HT_EMIT_DECL)
   [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `vs:term list`;`ts:int64 list`;`r:term option`;`base:int64`;`ws:int64 list`;
    `cap:num`;`dc:num`;`db:int64`;`heads:int64`;
    `pc + 20`;`stack:int64`;`ra:int64`] 6 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
