(* The tag and three saved words are the only writes before a call.
   Preserve code, input, character tables and every other header word. *)
needs "../../proof/typed_stack.ml";;
needs "../../proof/typed_d.ml";;

let ht_tg_start_room = new_definition
 `ht_tg_start_room intro pc stack ctx a bs tbl <=>
   nonoverlapping (ctx,512) (word_sub stack (word 408),408) /\
   ALLPAIRS nonoverlapping [(word pc,6957);(stack,8);(a,LENGTH(bs:byte list));(tbl,512)]
         (ht_tg_open_writes intro stack ctx)`;;

let HT_TG_START_ROOM = prove
 (`!intro pc stack ctx a bs tbl. ht_tg_start_room intro pc stack ctx a bs tbl ==>
    ALL (nonoverlapping (word pc,350))
      [(word_add ctx (word 400),8);(word_sub stack (word 8),8);
       (word_sub stack (word 16),8);(ht_tg_sp intro stack,8)] /\
    nonoverlapping (ctx,512) (word_sub stack (word 408),408) /\
    ALL (nonoverlapping (word pc,350)) (ht_tg_open_writes intro stack ctx) /\
    ALL (nonoverlapping (stack,8)) (ht_tg_open_writes intro stack ctx) /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_tg_open_writes intro stack ctx) /\
    ALL (nonoverlapping (tbl,512)) (ht_tg_open_writes intro stack ctx) /\
    ALL (nonoverlapping (word(pc+746),1843)) (ht_tg_open_writes intro stack ctx) /\
    ALL (nonoverlapping (word(pc+2589),2899)) (ht_tg_open_writes intro stack ctx)`,
  REWRITE_TAC[ht_tg_start_room;ALLPAIRS;ht_tg_open_writes;ALL;ht_tg_sp] THEN
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `intro:bool` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_TG_HEADER = prove
 (`!intro stack ctx i. i + 8 <= 512 /\ (i+8 <= 400 \/ 408 <= i) /\
    nonoverlapping (ctx,512) (word_sub stack (word 408),408) ==>
    ALL (nonoverlapping (word_add ctx (word i),8)) (ht_tg_open_writes intro stack ctx)`,
  REWRITE_TAC[ht_tg_open_writes;ALL;ht_tg_sp] THEN REPEAT GEN_TAC THEN
  BOOL_CASES_TAC `intro:bool` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_tg_launch = new_definition
 `ht_tg_launch intro pc stack ctx a bs tbl ra tag x y s <=>
    bytes_loaded s (word pc) ht_tg_code /\
    read RIP s = word(pc + (if intro then 162 else 108)) /\
    ht_tg_decode stack ra ctx tbl a bs s /\ read RDX s = tag /\ read R12 s = x /\ read R13 s = y`;;

let ht_tg_called = new_definition
 `ht_tg_called intro pc stack ctx a bs tbl ra tag x y s <=>
    ht_tg_saved pc stack ra ctx x y tag s /\
    read RIP s = word(pc + (if intro then 2589 else 746)) /\
    ht_tg_decode (ht_tg_sp intro stack) (word(pc + (if intro then 201 else 140))) ctx tbl a bs s /\
    (if intro then read R13 s = ht_tg_buf intro stack /\ read RCX s = word 16 /\
                   read R15 s = word_sub stack (word 144)
     else read R12 s = ht_tg_buf intro stack /\ read R15 s = word 16)`;;

let HT_TG_OPEN_CALL = prove
 (`!intro pc stack ctx a bs tbl ra tag x y.
    ht_tg_start_room intro pc stack ctx a bs tbl ==>
    ensures x86
     (ht_tg_launch intro pc stack ctx a bs tbl ra tag x y)
     (ht_tg_called intro pc stack ctx a bs tbl ra tag x y)
     (ht_tg_open_frame intro stack ctx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_tg_launch;ht_tg_called;ht_tg_decode;ht_tg_saved] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_TG_START_ROOM) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN MP_TAC(SPEC_ALL HT_TG_OPEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_OPEN_KEEP) THEN
  let ws = `ht_tg_open_writes intro stack ctx` in
  MP_TAC(INST [ws,`writes:(int64#num)list`] (SPEC_ALL HT_TG_TABLE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_PROTECTED_INPUT] THEN
  MAP_EVERY EXISTS_TAC [ws;`s:x86state`] THEN ASM_REWRITE_TAC[fst HT_TG_EXEC] THEN
  MATCH_MP_TAC HT_TG_HEADER THEN ASM_REWRITE_TAC[ARITH]);;

let HT_TG_RETURN_CALL = prove
 (`!intro pc stack ra ctx x y tag.
    ensures x86
     (\s. read RIP s = word(pc + (if intro then 201 else 140)) /\
          read RSP s = word_add (ht_tg_sp intro stack) (word 8) /\
          ht_tg_saved pc stack ra ctx x y tag s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read R12 s = x /\ read R13 s = y /\
          read (memory :> bytes64 (word_add ctx (word 400))) s = tag)
     ht_tg_close_frame`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_tg_saved] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPEC_ALL HT_TG_CLOSE) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TG_CLOSE_KEEP) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]);;
