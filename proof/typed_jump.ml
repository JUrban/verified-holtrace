(* The D and subset-t cases are tail calls after recording the opcode.
   Use the same last-tag footprint in both cases. *)
needs "../../proof/typed_route.ml";;

let ht_tg_log = new_definition
 `ht_tg_log ctx =
    MAYCHANGE [RIP] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_add ctx (word 400))]`;;

let HT_TG_LOG = prove
 (`!pc ctx tag claim.
    nonoverlapping (word pc,350) (word_add ctx (word 400),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tg_code /\
          read RIP s = word(pc + (if claim then 96 else 74)) /\
          read RBX s = ctx /\ read RDX s = tag)
     (\s. read RIP s = word(pc + (if claim then 5827 else 5488)) /\
          read (memory :> bytes64 (word_add ctx (word 400))) s = tag)
     (ht_tg_log ctx)`,
  REWRITE_TAC[ht_tg_log] THEN REPEAT GEN_TAC THEN BOOL_CASES_TAC `claim:bool` THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN X86_SIM_TAC HT_TG_EXEC [1;2]);;

let HT_TG_LOG_KEEP = prove
 (`!ctx s t. ht_tg_log ctx s t ==>
    ht_claim_regs s t /\ read RSP t = read RSP s /\ read RDI t = read RDI s /\
    read RSI t = read RSI s /\ ht_protected [(word_add ctx (word 400),8)] s t`,
  REWRITE_TAC[ht_tg_log;ht_claim_regs] THEN HT_PROTECT_TAC);;

let HT_TG_D_OR_FAIL = prove
 (`!tag fresh pending. tag = word 68 ==>
    ht_tg_route tag fresh pending =
      (if val fresh <= 1 /\ pending = word 0 then 74 else 61)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[ht_tg_route;GSYM NOT_LE] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[ARITH] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_TG_D_KEEP = prove
 (`!ctx stack s t. ht_dr_changes ctx stack s t ==>
    ht_claim_regs s t /\ ht_protected [(word_sub stack (word 8),8);(word_add ctx (word 392),8)] s t`,
  REWRITE_TAC[ht_dr_changes;ht_claim_regs] THEN HT_PROTECT_TAC);;

let HT_TG_TABLE = prove
 (`!writes s t tbl.
    ht_protected writes s t /\ ALL (nonoverlapping (tbl,512)) writes /\
    ht_digits tbl s /\ ht_shorts tbl s ==>
    ht_digits tbl t /\ ht_shorts tbl t`,
  REWRITE_TAC[HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THENL
   [EXISTS_TAC `read (memory :> bytes8 (word_add tbl (word i))) s`;
    EXISTS_TAC `read (memory :> bytes8 (word_add tbl (word(i+256)))) s`] THEN
  (CONJ_TAC THENL [ALL_TAC;ASM_SIMP_TAC[]]) THEN MATCH_MP_TAC HT_PROTECTED_BYTE THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`512`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let ht_tg_decode = new_definition
 `ht_tg_decode stack ra ctx tbl a bs s <=>
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
    ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s`;;

let HT_TG_DECODE_STEP = prove
 (`!stack ra ctx tbl a bs s t. ht_tg_step s t /\ ht_tg_decode stack ra ctx tbl a bs s ==>
    ht_tg_decode stack ra ctx tbl a bs t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_og_saved;ht_claim_regs] o MATCH_MP HT_TG_STEP) MP_TAC) THEN
  ASM_REWRITE_TAC[ht_tg_decode;ht_input;ht_digits;ht_shorts;READ_COMPONENT_COMPOSE]);;

let HT_TG_WORD_SAVED = prove
 (`!b a s t. ht_protected [(b,8)] s t /\ nonoverlapping (a,8) (b,8) ==>
    read (memory :> bytes64 a) t = read (memory :> bytes64 a) s`,
  REWRITE_TAC[ht_protected;ALL;bytes64;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_TG_DECODE_LOG = prove
 (`!stack ra ctx tbl a bs s t.
    ALL (\r. nonoverlapping r (word_add ctx (word 400),8)) [(stack,8);(a,LENGTH bs);(tbl,512)] /\
    ht_tg_log ctx s t /\ ht_tg_decode stack ra ctx tbl a bs s ==>
    ht_tg_decode stack ra ctx tbl a bs t`,
  REWRITE_TAC[ht_tg_decode;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_TG_LOG_KEEP) THEN
  MP_TAC(INST [`[(word_add ctx (word 400):int64,8)]`,`writes:(int64#num)list`] (SPEC_ALL HT_TG_TABLE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL];STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ALL_TAC;ALL_TAC;MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`[(word_add ctx (word 400):int64,8)]`;`s:x86state`] THEN ASM_REWRITE_TAC[ALL]] THEN
  MATCH_MP_TAC EQ_TRANS THENL
   [EXISTS_TAC `read (memory :> bytes64 stack) s`;
    EXISTS_TAC `read (memory :> bytes64 (word_add ctx (word 144))) s`] THEN
  (CONJ_TAC THENL [ALL_TAC;ASM_REWRITE_TAC[]]) THEN MATCH_MP_TAC HT_TG_WORD_SAVED THEN
  EXISTS_TAC `word_add ctx (word 400):int64` THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;
