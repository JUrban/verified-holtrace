(* Publish a checked term and type, keeping the name count in R11. *)
needs "../../proof/emit.ml";;
needs "../../proof/bind.ml";;
needs "../../proof/pair.ml";;

let ht_atom_mc = define_assert_from_elf "ht_atom_mc" "../atom.o"
 ([0x48;0x8b;0x44;0x24;0x10;0x48;0x3b;0x44;0x24;0x18;0x73;0x3d;
   0x41;0x51;0xe8;0x39;0x00;0x00;0x00;0x5a;0x49;0x89;0xf0;0x48;
   0x8b;0x7c;0x24;0x08;0x48;0x8b;0x74;0x24;0x10;0x48;0x8b;0x4c;
   0x24;0x18]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_emit_mc)))
  @ [0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_bind_mc))));;

let HT_ATOM_EXEC = X86_MK_EXEC_RULE ht_atom_mc;;

let HT_INTERN_FRAME = prove
 (`!r hash ts base tbl bins s.
     ht_intern_result hash ts base tbl bins r s <=>
     (r = NONE ==> read RAX s = word 0 /\ ht_storage hash ts base s /\
                   ht_heads hash ts tbl bins s) /\
     (!p. r = SOME p ==> read RAX s = word(SND p) /\
                   ht_storage hash (FST p) base s /\ ht_heads hash (FST p) tbl bins s)`,
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[ht_intern_result;option_DISTINCT;option_INJ] THEN MESON_TAC[]);;

let ht_atom_spec =
 `!names types nodes vs ts tm k y base cap heads mb ws slots pc stack ra.
    ht_dag names types nodes ts /\ ht_key names types nodes k tm /\ val k < 2 EXP 63 /\
    types y (typeof tm) /\ y < 2 EXP 31 /\
    ht_entries (ht_reference types nodes) vs ws /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\ LENGTH ws <= slots /\ slots <= 2 EXP 61 /\
    nonoverlapping (word pc,LENGTH ht_atom_mc) (word_sub stack (word 16),16) /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 28)) /\
    ALL (nonoverlapping (mb,8*slots)) [(base,16*cap);(heads,8*(2 EXP 28))] /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_atom_mc);(word_sub stack (word 16),48)]
      [(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_atom_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = mb /\
           read (memory :> bytes64 (word_add stack (word 16))) s = word(LENGTH ws) /\
           read (memory :> bytes64 (word_add stack (word 24))) s = word slots /\
           C_ARGUMENTS [base;word(LENGTH ts);word cap;k;heads;word y] s /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s /\
           ht_arena mb ws s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_emit_post names types nodes vs ts (SOME tm) mb slots cap base heads s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap);memory :> bytes(heads,8*(2 EXP 28));
                  memory :> bytes(mb,8*slots)])`;;

let HT_ATOM_TERM = prove
 (ht_atom_spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_ATOM_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_arena;HT_STORAGE;ht_heads] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(ws:int64 list)):int64) = LENGTH ws /\
                val(word slots:int64) = slots /\ cap <= 2 EXP 60` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN ASM_CASES_TAC `LENGTH(ws:int64 list) < slots` THENL
   [ALL_TAC; X86_STEPS_TAC HT_ATOM_EXEC (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_emit_post;VAL_WORD_0] THEN ASM_MESON_TAC[ht_entries;LE_ANTISYM;NOT_LT]] THEN
  ASSUME_TAC(SPECL [`cap:num`;`k:int64`] HT_TERM_HASH_BOUND) THEN
  X86_STEPS_TAC HT_ATOM_EXEC (1--5) THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_atom_mc,HT_ATOM_EXEC,76,ht_bind_mc,REWRITE_RULE[HT_STORAGE;ht_heads] HT_TERM_ATOM)
   [`ts:int64 list`;`k:int64`;`base:int64`;`cap:num`;`heads:int64`;`pc + 76`;
    `word_sub stack (word 16):int64`;`word(pc+19):int64`] 6 THEN
  HT_PAIR_STACK_TAC THEN
  SUBGOAL_THEN `?id mem. read RAX s6 = id /\ read memory s6 = mem`
    (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THENL [MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `ht_intern_result (ht_term_hash cap) ts base heads (2 EXP 28)
                (ht_intern (ht_term_hash cap) cap ts k) s6` THEN
  ASM_REWRITE_TAC[HT_INTERN_FRAME;HT_STORAGE;ht_heads;READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN(fun snap ->
    X86_STEPS_TAC HT_ATOM_EXEC [7] THEN HT_PAIR_STACK_TAC THEN
    X86_STEPS_TAC HT_ATOM_EXEC (8--11) THEN
    SUBGOAL_THEN `ht_intern_result (ht_term_hash cap) ts base heads (2 EXP 28)
                   (ht_intern (ht_term_hash cap) cap ts k) s11` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[HT_INTERN_FRAME;HT_STORAGE;ht_heads;READ_COMPONENT_COMPOSE] THEN
      ACCEPT_TAC snap;ALL_TAC]) THEN
  SUBGOAL_THEN `ht_decl_post names types nodes ts (SOME tm) cap base heads s11` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_DECL_OUTPUT THEN
    MAP_EVERY EXISTS_TAC [`typeof tm`;`y:num`;`k:int64`] THEN
    ASM_REWRITE_TAC[option_DISTINCT;option_INJ] THEN
    GEN_TAC THEN DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[GSYM HT_HAS_TYPE] THEN
    ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[ht_key] (ASSUME `ht_key names types nodes k tm`)));ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_atom_mc,HT_ATOM_EXEC,38,ht_emit_mc,REWRITE_RULE[ht_arena] HT_EMIT_DECL)
   [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `vs:term list`;`ts:int64 list`;`SOME(tm:term)`;`mb:int64`;`ws:int64 list`;
    `slots:num`;`cap:num`;`base:int64`;`heads:int64`;
    `pc + 38`;`stack:int64`;`ra:int64`] 12 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
