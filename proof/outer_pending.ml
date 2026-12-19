(* The c decoder and the C preflight may reject before calling the
   corresponding subroutines. Recover the driver on either path. *)
needs "../../proof/outer_user.ml";;
needs "../../proof/outer_checked_slot.ml";;

let ht_outer_return_to = new_definition
 `ht_outer_return_to u xs more pc stack ctx s <=>
    bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    read (memory :> bytes64 (word_sub (word_sub stack (word 24)) (word 8))) s = word(pc+54) /\
    read RBX s = ctx /\ read R12 s = (word_add u (word(2 + LENGTH xs))) /\
    read R13 s = word(LENGTH more) /\
    ht_input s (word_add u (word(2 + LENGTH xs))) more`;;

let ht_outer_abort_spec =
 `!pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u xs more line st s.
    ht_outer_return_to u xs more pc stack (FST layout) s /\
    read RIP s = word((pc+15185)+737) /\ read RSP s = word_sub (word_sub stack (word 24)) (word 8) /\
    ht_drive_saved stack ra b x y s ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more line st) s`;;

let HT_OUTER_ABORT = prove
 (ht_outer_abort_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_return_to] THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`pc+15185`;`word_sub (word_sub stack (word 24)) (word 8):int64`;`word(pc+54):int64`] HT_OD_BAD) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[WORD_RULE `word_add (word_sub x (word 8)) (word 8):int64 = x`] THEN
  STRIP_TAC THEN MATCH_MP_TAC HT_OUTER_REJECT THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_visit_post;ht_claim_regs] o
    MATCH_MP (SPEC `stack:int64` HT_OQ_BAD_FRAME)) THEN
  FIRST_ASSUM (ASSUME_TAC o last o CONJUNCTS o MATCH_MP (SPEC `stack:int64` HT_OG_FINISH_FRAME)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;ht_drive_saved;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_drive_resume;bytes_loaded;ht_input;ht_drive_saved;READ_COMPONENT_COMPOSE]);;

let ht_outer_return_to_spec =
 `!a bs pc stack ctx writes u input c xs more fresh s t.
    ht_outer_exit_clear a bs pc stack writes /\
    ALL (nonoverlapping (word_sub (word_sub stack (word 24)) (word 8),8)) writes /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_outer_landing u c xs more pc (word_sub stack (word 24)) ctx fresh s /\
    ht_claim_regs s t /\ ht_protected writes s t ==>
    ht_outer_return_to u xs more pc stack ctx t /\ ht_input t (word_add u (word 1)) xs`;;

let HT_OUTER_RETURN_TO = prove
 (ht_outer_return_to_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_exit_clear;ht_outer_landing;ht_claim_regs;ht_outer_return_to] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ALL_TAC;ALL_TAC;
    MP_TAC(SPECL [`word_sub (word_sub stack (word 24)) (word 8):int64`;`writes:(int64#num)list`;`s:x86state`;`t:x86state`]
       HT_OUTER_WORD) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OUTER_PART THEN
    MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_OUTER_SUFFIX THEN MAP_EVERY EXISTS_TAC [`input:byte list`;`c:byte`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OUTER_PAYLOAD THEN
    MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`] THEN
    ASM_REWRITE_TAC[]] THEN REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[fst HT_OG_EXEC;ht_input;GSYM bytes_loaded]);;

let ht_outer_scratch = new_definition
 `ht_outer_scratch a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc writes <=>
    ht_outer_exit_clear a bs pc stack writes /\
    ALL (nonoverlapping (word_sub (word_sub stack (word 24)) (word 8),8)) writes /\
    ht_outer_isolated pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_outer_clear pc (FST layout) root pins ptr ws axs symbols nc writes`;;

let ht_outer_retain_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc
    u input c xs more env rest fresh tys tms db ns pending writes s t.
    ht_outer_scratch a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc writes /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_outer_landing u c xs more pc (word_sub stack (word 24)) (FST layout) fresh s /\
    ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest fresh tms (SOME(val c)) u input (tys,tms,db,ns,pending) s /\
    ht_claim_regs s t /\ ht_protected writes s t ==>
    ht_outer_return_to u xs more pc stack (FST layout) t /\ ht_input t (word_add u (word 1)) xs /\
    ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest fresh tms (SOME(val c)) u input (tys,tms,db,ns,pending) t`;;

let HT_OUTER_RETAIN = prove
 (ht_outer_retain_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_scratch;HT_OUTER_SPLIT] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_outer_fixed] o CONJUNCT1 o
    REWRITE_RULE[ht_outer_extra] o check (fun h -> fst(strip_comb(concl h)) = `ht_outer_extra`)) THEN
  MP_TAC(SPECL ([`a:int64`;`bs:byte list`;`pc:num`;`stack:int64`;ht_t_ctx;`writes:(int64#num)list`] @
     ht_outer_row @ [`fresh:bool`;`s:x86state`;`t:x86state`]) HT_OUTER_RETURN_TO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_PROTECT THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`pc:num`;ht_t_ctx;`root:int64`;el 22 ht_outer_params;`ptr:int64`;`ws:int16 list`;`axs:num->int64#int16 list`;
      `symbols:int64`;`nc:num`;`env:(string#term)list`;`rest:(string#term option)list`;`fresh:bool`;
      `tms:term list`;`SOME(val(c:byte))`;`writes:(int64#num)list`] HT_OUTER_EXTRA_SAFE) THEN
    ASM_REWRITE_TAC[ht_ev_safe] THEN DISCH_THEN(MP_TAC o SPECL [`s:x86state`;`t:x86state`]) THEN
    ASM_REWRITE_TAC[]]);;
