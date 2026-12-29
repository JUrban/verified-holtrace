(* The comparison has read access to three disjoint ID spaces. Its
   only writable storage is the unoccupied part of the scratch stack. *)
needs "../outer-proof/tdispatch.ml";;

let HT_TM_POP_KEEP = prove
 (`!s t. ht_tm_pop_frame s t ==> !w d. ht_sm_keep w d s t`,
  SUBGOAL_THEN `!s t. ht_tm_pop_frame s t ==>
    ht_sm_regs s t /\ read RSI t = read RSI s /\ read memory t = read memory s` MP_TAC THENL
   [REWRITE_TAC[ht_tm_pop_frame;ht_sm_regs;ht_claim_regs] THEN HT_READ_FRAME_TAC;
    REWRITE_TAC[ht_sm_keep;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]]);;

let ht_tm_reads = new_definition
 `ht_tm_reads pc base wire tb nodes named types names p il s <=>
    bytes_loaded s (word pc) ht_tmatch_mc /\ ht_tm_pairs types (read memory s) p il /\
    (!i a. nodes (val i) a ==>
       ht_lkey named types nodes (read (memory :> bytes64 (ht_key_addr base i)) s) a) /\
    (!i a. named (val i) a ==>
       ht_key names types named (read (memory :> bytes64 (ht_key_addr wire i)) s) a) /\
    (!i a. types (val i) a ==>
       ht_tykey names types (read (memory :> bytes64 (ht_key_addr tb i)) s) a)`;;

let ht_tm_site = new_definition
 `ht_tm_site pc base wire tb nodes named types names p il w s <=>
    nonoverlapping (word pc,616) (w,3145728) /\ ht_codes names /\ ht_codes types /\
    LENGTH il < 2 EXP 64 /\
    !t. ht_protected [(w,3145728)] s t ==> ht_tm_reads pc base wire tb nodes named types names p il t`;;

let ht_tm_state = new_definition
 `ht_tm_state pc base wire tb nodes named types names p il w d s <=>
    ht_tm_site pc base wire tb nodes named types names p il w s /\
    read RDI s = base /\ read RSI s = wire /\ read RDX s = p /\
    read RCX s = word(LENGTH il) /\ read R8 s = tb /\
    read R15 s = w /\ read R14 s = word d`;;

let HT_TM_SITE = prove
 (`!pc base wire tb nodes named types names p il w s.
    ht_tm_site pc base wire tb nodes named types names p il w s ==>
    ht_tm_reads pc base wire tb nodes named types names p il s`,
  REWRITE_TAC[ht_tm_site;ht_protected] THEN MESON_TAC[]);;

let HT_TM_ADVANCE = prove
 (`!pc base wire tb nodes named types names p il w s t.
    ht_tm_site pc base wire tb nodes named types names p il w s /\ ht_protected [(w,3145728)] s t
    ==> ht_tm_site pc base wire tb nodes named types names p il w t`,
  REWRITE_TAC[ht_tm_site] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN
  ASM_MESON_TAC[]);;

let HT_TM_RESUME = prove
 (`!pc base wire tb nodes named types names p il w d s t j r.
    ht_tm_state pc base wire tb nodes named types names p il w d s /\ ht_sm_keep w r s t /\
    read R14 t = word j ==> ht_tm_state pc base wire tb nodes named types names p il w j t`,
  REWRITE_TAC[ht_tm_state;ht_sm_keep;ht_sm_regs] THEN MESON_TAC[HT_TM_ADVANCE]);;

let HT_TM_ADDR = prove
 (`!pc base wire tb nodes named types names p il w s d.
    ht_tm_site pc base wire tb nodes named types names p il w s /\ d < 393216
    ==> nonoverlapping (word pc,616) (ht_cell w d,8)`,
  REWRITE_TAC[ht_tm_site;ht_cell] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let ht_tm_args =
 [`pc:num`;`base:int64`;`wire:int64`;`tb:int64`;`nodes:num->ht_local->bool`;
  `named:num->term->bool`;`types:num->type->bool`;`names:num->string->bool`;`p:int64`;`il:(type#type)list`;`w:int64`];;

let ht_tm_state_tac st =
  let h = REWRITE_RULE[ht_tm_state] (ASSUME st) in
  let site = CONJUNCT1 h in
  STRIP_ASSUME_TAC h THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_tm_reads] (MATCH_MP HT_TM_SITE site)) THEN
  MAP_EVERY ASSUME_TAC (tl(butlast(CONJUNCTS(REWRITE_RULE[ht_tm_site] site))));;

let ht_tm_rd_tac th =
  let rd,keep = CONJ_PAIR(MATCH_MP HT_SM_READ th) in
  ASSUME_TAC rd THEN ASSUME_TAC(SPECL [`w:int64`;`d:num`] keep);;

let ht_tm_resume_tac d r s =
  MATCH_MP_TAC HT_TM_RESUME THEN MAP_EVERY EXISTS_TAC [d;s;r] THEN ASM_REWRITE_TAC[];;

