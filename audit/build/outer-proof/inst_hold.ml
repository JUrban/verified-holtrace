(* The private pair array is live only between an S/T packet and
   its claim. A stale length after successful publication is harmless. *)
needs "../outer-proof/sub_route.ml";;
needs "../outer-proof/claim_frame.ml";;

let ht_i_pending = new_definition
 `ht_i_pending pending <=>
    (?j il. pending = SOME(HInst j il)) \/ (?j il. pending = SOME(HType j il))`;;

let ht_i_pairs = new_definition
 `ht_i_pairs ctx base cap pending ps s <=>
    read (memory :> bytes64 (word_add ctx (word 288))) s = base /\
    read (memory :> bytes64 (word_add ctx (word 296))) s = word cap /\
    (ht_i_pending pending ==>
       2 * LENGTH ps <= cap /\
       read (memory :> bytes64 (word_add ctx (word 304))) s = word(2*LENGTH ps) /\
       ht_arena base (REVERSE (MAP word (ht_pair_ids ps))) s)`;;

let ht_i_hold = new_definition
 `ht_i_hold ctx pc base cap
     (a:int64,bs:byte list,tys:type list,tms:term list,db:(term list#term)list,
      ns:(num list)list,pending) ps s <=>
    bytes_loaded s (word(pc+5422)) ht_sub_mc /\
    ht_i_pairs ctx base cap pending ps s`;;

let ht_i_aux = new_definition
 `ht_i_aux ctx pc base cap cells ends room limit code q ps s <=>
    ht_proof_aux ctx (pc+568) cells ends room limit code q [] s /\
    ht_i_hold ctx pc base cap q ps s`;;

let ht_i_hold_clear = new_definition
 `ht_i_hold_clear ctx pc base cap writes <=>
    ALL (nonoverlapping (word(pc+5422),LENGTH ht_sub_mc)) writes /\
    ALL (nonoverlapping (word_add ctx (word 288),24)) writes /\
    ALL (nonoverlapping (base,8*cap)) writes`;;

let ht_i_keep_spec =
 `!ctx pc base cap writes s t q ps.
    ht_i_hold_clear ctx pc base cap writes /\ ht_protected writes s t /\
    ht_i_hold ctx pc base cap q ps s ==> ht_i_hold ctx pc base cap q ps t`;;

let ht_i_advance_spec =
 `!ctx pc base cap s st st' a bs q rest ps k xs.
    ~(k = 116) /\ ~(k = 83 \/ k = 84) /\ ht_advance (CONS k xs) st = SOME st' /\
    ht_i_hold ctx pc base cap (a,bs,st) ps s ==>
    ht_i_hold ctx pc base cap (q,rest,st') ps s`;;

let HT_I_KEEP = prove
 (ht_i_keep_spec,
  REWRITE_TAC[FORALL_PAIR_THM;ht_i_hold;ht_i_hold_clear;ht_i_pairs;bytes_loaded;GSYM ht_input] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pairs")))))) THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
    let keep = MATCH_MP HT_PROTECTED_WORDS (CONJ th h) in
    if not (vfree_in `ctx:int64` (concl keep)) then failwith "metadata" else
    MAP_EVERY (fun j -> MP_TAC(SPEC j (REWRITE_RULE[ht_same_words] keep)) THEN
     REWRITE_TAC[ARITH;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC)
      [`0`;`8`;`16`])) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[HT_PROTECTED_INPUT];DISCH_TAC] THEN
  REMOVE_THEN "pairs" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_KEEP_ARENA THEN
  MAP_EVERY EXISTS_TAC [`cap:num`;`s:x86state`] THEN
  ASM_REWRITE_TAC[LENGTH_REVERSE;LENGTH_MAP;HT_PAIR_LENGTH] THEN
  MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC `writes:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

let HT_I_OTHER = prove
 (`!tys tms n k xs r. ~(k = 83 \/ k = 84) /\
    ht_read_inference tys tms n (CONS k xs) = SOME r ==> ~ht_i_pending (SOME r)`,
  REWRITE_TAC[HT_PACKET;ht_saved_rule;ht_i_pending;option_INJ] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[distinctness "ht_rule"] THEN ASM_MESON_TAC[]);;

let HT_I_ADVANCE = prove
 (ht_i_advance_spec,
  REWRITE_TAC[FORALL_PAIR_THM;ht_i_hold;ht_i_pairs] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `~(ht_kind (CONS k xs) = 3)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_kind;HD] THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_advance] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;option_INJ;option_DISTINCT;PAIR_EQ] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = `p2':ht_rule option`
    then SUBST_ALL_TAC(SYM th) else failwith "pending") THEN
  ASM_REWRITE_TAC[prove(`~ht_i_pending NONE`,REWRITE_TAC[ht_i_pending;option_DISTINCT])] THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
     ASSUME_TAC(MATCH_MP HT_I_OTHER (CONJ th h)))) THEN ASM_REWRITE_TAC[]);;

let ht_i_clear = new_definition
 `ht_i_clear ctx pc base cap cells ends room limit code writes <=>
    ht_proof_clear ctx (pc+568) cells ends room limit code writes /\
    ht_i_hold_clear ctx pc base cap writes`;;

let HT_I_AUX_KEEP = prove
 (`!ctx pc base cap cells ends room limit code writes s t q ps.
    ht_i_clear ctx pc base cap cells ends room limit code writes /\ ht_protected writes s t /\
    ht_i_aux ctx pc base cap cells ends room limit code q ps s ==>
    ht_i_aux ctx pc base cap cells ends room limit code q ps t`,
  REWRITE_TAC[ht_i_aux;ht_i_clear] THEN MESON_TAC[HT_PROOF_KEEP;HT_I_KEEP]);;

let HT_I_AUX_ADVANCE = prove
 (`!ctx pc base cap cells ends room limit code s st st' a bs q rest ps k xs.
    ~(k = 116) /\ ~(k = 83 \/ k = 84) /\ ht_advance (CONS k xs) st = SOME st' /\
    ht_i_aux ctx pc base cap cells ends room limit code (a,bs,st) ps s ==>
    ht_i_aux ctx pc base cap cells ends room limit code (q,rest,st') ps s`,
  REWRITE_TAC[ht_i_aux] THEN MESON_TAC[HT_PROOF_ADVANCE;HT_I_ADVANCE]);;

let HT_I_DECL = prove
 (`!k. ht_declaration_opcode k ==> ~(k = 116) /\ ~(k = 83 \/ k = 84)`,
  REWRITE_TAC[ht_declaration_opcode] THEN ARITH_TAC);;

let HT_I_FIXED = prove
 (`!k unary. ht_fixed_tag k unary ==> ~(k = 116) /\ ~(k = 83 \/ k = 84)`,
  GEN_TAC THEN MATCH_MP_TAC bool_INDUCT THEN REWRITE_TAC[ht_fixed_tag] THEN ARITH_TAC);;

let ht_i_place = new_definition
 `ht_i_place layout pc stack base cap cells ends room limit code <=>
    ht_i_clear (FST layout) pc base cap cells ends room limit code
      (ht_writable layout (word_sub (word_sub stack (word 24)) (word 8))) /\
    ht_i_clear (FST layout) pc base cap cells ends room limit code
      [(word_sub (word_sub stack (word 24)) (word 16),16)] /\
    ht_i_clear (FST layout) pc base cap cells ends room limit code
      [(word_sub stack (word 32),32)] /\
    ht_i_clear (FST layout) pc base cap cells ends room limit code
      (ht_qwrites (word_sub stack (word 24)) (FST layout))`;;

let ht_i_pending_spec =
 `!layout pc stack base cap cells ends room limit code.
    ht_i_place layout pc stack base cap cells ends room limit code ==>
    ht_aux_pending layout stack (ht_i_aux (FST layout) pc base cap cells ends room limit code)`;;

let HT_I_PENDING = prove
 (ht_i_pending_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_i_place;ht_aux_pending;ht_other_stable] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MATCH_MP_TAC HT_ADVANCES_PLAIN THEN BETA_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_wrapper_frame]) THEN
    ASM_MESON_TAC[HT_I_AUX_KEEP;HT_I_AUX_ADVANCE;HT_I_DECL];
    ASM_MESON_TAC[HT_I_AUX_KEEP;HT_DRIVE_PROTECTED];
    ASM_MESON_TAC[HT_I_AUX_KEEP;HT_INIT_PROTECTED];
    DISCH_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_queue_effect;GSYM ht_qwrites]) THEN
    ASM_MESON_TAC[HT_I_AUX_KEEP;HT_I_AUX_ADVANCE;HT_I_FIXED]]);;

