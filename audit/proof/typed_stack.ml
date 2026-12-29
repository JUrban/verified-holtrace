(* The b and A wrappers save both remaining-input registers. For A
   the 256-byte descriptor buffer precedes the 16 type arguments. *)
needs "../../proof/typed_jump.ml";;

let ht_tg_sp = new_definition
 `ht_tg_sp intro stack = word_sub stack (word(if intro then 408 else 168)):int64`;;

let ht_tg_buf = new_definition
 `ht_tg_buf intro stack = word_sub stack (word(if intro then 400 else 160)):int64`;;

let ht_tg_open_frame = new_definition
 `ht_tg_open_frame intro stack ctx =
    MAYCHANGE [RIP;RSP;R12;R13;R15;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_add ctx (word 400));
               memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16));
               memory :> bytes64 (ht_tg_sp intro stack)]`;;

let ht_tg_open_spec =
 `!intro pc stack ctx tag x y.
    ALL (nonoverlapping (word pc,350))
      [(word_add ctx (word 400),8);(word_sub stack (word 8),8);
       (word_sub stack (word 16),8);(ht_tg_sp intro stack,8)] /\
    nonoverlapping (ctx,512) (word_sub stack (word 408),408) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tg_code /\
          read RIP s = word(pc + (if intro then 162 else 108)) /\
          read RBX s = ctx /\ read RSP s = stack /\ read RDX s = tag /\
          read R12 s = x /\ read R13 s = y)
     (\s. read RIP s = word(pc + (if intro then 2589 else 746)) /\
          read RSP s = ht_tg_sp intro stack /\
          read (memory :> bytes64 (ht_tg_sp intro stack)) s = word(pc + (if intro then 201 else 140)) /\
          read (memory :> bytes64 (word_add ctx (word 400))) s = tag /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = x /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = y /\
          (if intro then read R13 s = ht_tg_buf intro stack /\ read RCX s = word 16 /\
                         read R15 s = word_sub stack (word 144)
           else read R12 s = ht_tg_buf intro stack /\ read R15 s = word 16))
     (ht_tg_open_frame intro stack ctx)`;;

let ht_tg_offsets =
 [WORD_RULE `word_sub (word_sub s (word 16)) (word 384):int64 = word_sub s (word 400)`;
  WORD_RULE `word_sub (word_sub s (word 16)) (word 144):int64 = word_sub s (word 160)`;
  WORD_RULE `word_sub (word_sub s (word 400)) (word 8):int64 = word_sub s (word 408)`;
  WORD_RULE `word_sub (word_sub s (word 160)) (word 8):int64 = word_sub s (word 168)`;
  WORD_RULE `word_add (word_sub s (word 400)) (word 256):int64 = word_sub s (word 144)`;
  WORD_RULE `word_add (word_sub s (word 400)) (word 384):int64 = word_sub s (word 16)`;
  WORD_RULE `word_add (word_sub s (word 160)) (word 144):int64 = word_sub s (word 16)`;
  WORD_RULE `word_add (word_sub s (word 408)) (word 8):int64 = word_sub s (word 400)`;
  WORD_RULE `word_add (word_sub s (word 168)) (word 8):int64 = word_sub s (word 160)`];;

let HT_TG_OPEN = prove
 (ht_tg_open_spec,
  REWRITE_TAC[ALL;ht_tg_sp;ht_tg_buf;ht_tg_open_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  BOOL_CASES_TAC `intro:bool` THEN REWRITE_TAC[ht_tg_sp] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TG_EXEC [1;2;3] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_TG_EXEC [4] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_tg_offsets) THENL
   [X86_STEPS_TAC HT_TG_EXEC (5--8);X86_STEPS_TAC HT_TG_EXEC (5--7)] THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_tg_offsets) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC ht_tg_offsets THEN TRY MONOTONE_MAYCHANGE_TAC);;

let ht_tg_open_writes = new_definition
 `ht_tg_open_writes intro stack ctx =
   [(word_add ctx (word 400):int64,8);(word_sub stack (word 16),16);(ht_tg_sp intro stack,8)]`;;

let HT_TG_OPEN_KEEP = prove
 (`!intro stack ctx s t. ht_tg_open_frame intro stack ctx s t ==>
    read RBX t = read RBX s /\ read RDI t = read RDI s /\ read RSI t = read RSI s /\
    ht_protected (ht_tg_open_writes intro stack ctx) s t`,
  REWRITE_TAC[ht_tg_open_frame;ht_tg_open_writes;ht_tg_sp] THEN
  GEN_TAC THEN BOOL_CASES_TAC `intro:bool` THEN REWRITE_TAC[] THEN HT_PROTECT_TAC);;

let ht_tg_close_frame = new_definition
 `ht_tg_close_frame =
    MAYCHANGE [RIP;RSP;R12;R13] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_TG_CLOSE_KEEP = prove
 (`!s t. ht_tg_close_frame s t ==>
    read RBX t = read RBX s /\ read RAX t = read RAX s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_tg_close_frame] THEN HT_READ_FRAME_TAC);;

let HT_TG_CLOSE = prove
 (`!intro pc stack ra x y.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tg_code /\
          read RIP s = word(pc + (if intro then 201 else 140)) /\
          read RSP s = word_add (ht_tg_sp intro stack) (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = x /\
          read (memory :> bytes64 (word_sub stack (word 16))) s = y /\
          read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read R12 s = x /\ read R13 s = y)
     ht_tg_close_frame`,
  REWRITE_TAC[ht_tg_close_frame;ht_tg_sp;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  BOOL_CASES_TAC `intro:bool` THEN REWRITE_TAC ht_tg_offsets THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TG_EXEC [1] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_tg_offsets) THEN
  X86_STEPS_TAC HT_TG_EXEC [2] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_TG_EXEC [3] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_TG_EXEC [4] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_tg_saved = new_definition
 `ht_tg_saved pc stack ra ctx x y tag s <=>
    bytes_loaded s (word pc) ht_tg_code /\
    read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_sub stack (word 8))) s = x /\
    read (memory :> bytes64 (word_sub stack (word 16))) s = y /\
    read (memory :> bytes64 (word_add ctx (word 400))) s = tag`;;

let ht_tg_restore_site = new_definition
 `ht_tg_restore_site pc stack ctx writes <=>
    ALLPAIRS nonoverlapping [(word pc,350);(stack:int64,8);
       (word_sub stack (word 8),8);(word_sub stack (word 16),8);
       (word_add ctx (word 400),8)] writes`;;

let HT_TG_SAVED = prove
 (`!pc stack ra ctx x y tag writes s t.
    ht_tg_restore_site pc stack ctx writes /\ ht_tg_saved pc stack ra ctx x y tag s /\
    ht_protected writes s t ==> ht_tg_saved pc stack ra ctx x y tag t`,
  REWRITE_TAC[ht_tg_restore_site;ht_tg_saved;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME] THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[fst HT_TG_EXEC]);;

let ht_tg_sub_effect = new_definition
 `ht_tg_sub_effect intro stack ctx writes s t <=>
    ht_claim_regs s t /\
    ht_protected (APPEND (ht_tg_open_writes intro stack ctx) writes) s t`;;

let HT_TG_SUB_EFFECT = prove
 (`!intro stack ctx writes s t u v.
    ht_tg_open_frame intro stack ctx s t /\ read RBX u = read RBX t /\
    ht_protected writes t u /\ ht_tg_close_frame u v /\
    read R12 v = read R12 s /\ read R13 v = read R13 s ==>
    ht_tg_sub_effect intro stack ctx writes s v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_OPEN_KEEP) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_CLOSE_KEEP) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_tg_sub_effect;ht_claim_regs;ht_protected;ALL_APPEND;READ_COMPONENT_COMPOSE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;
