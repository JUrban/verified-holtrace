(* The 3578-byte gate contains the two branch targets after the original
   scheme checker. Prove the offsets from the asserted object itself. *)
needs "../outer-proof/opaque_call.ml";;
needs "../../proof/flex_dynamic.ml";;

let HT_FX_PARTS = prove
 (`!pc s. bytes_loaded s (word pc) ht_opaquegate_mc ==>
    bytes_loaded s (word(pc+2497)) ht_flex_mc /\
    bytes_loaded s (word((pc+2497)+255)) ht_defeq_mc /\
    bytes_loaded s (word((pc+2497)+486)) ht_seal_mc`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[HT_DEFEQ_BYTES;GSYM ADD_ASSOC;ARITH] THEN
  MAP_EVERY (fun (off,len) ->
    MP_TAC(SPECL [`s:x86state`;`word pc:int64`;`ht_opaquegate_mc`;off;len]
                 BYTES_LOADED_SUB_LIST))
    [`2497`,`255`;`2752`,`119`;`2871`,`112`;`2983`,`417`] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ht_opaquegate_mc;ht_flex_mc;ht_equation_mc;ht_defhead_mc;ht_seal_mc] THEN
  CONV_TAC (ONCE_DEPTH_CONV SUB_LIST_CONV) THEN SIMP_TAC[]);;


let ht_fz_pin = new_definition
 `ht_fz_pin intro pin = if intro then pin else word_sub pin (word 48):int64`;;

let HT_FZ_PIN = prove
 (`!intro pin. ht_oc_pin intro pin =
     word_add (ht_fz_pin intro pin) (word(if intro then 16 else 32))`,
  GEN_TAC THEN BOOL_CASES_TAC `intro:bool` THEN REWRITE_TAC[ht_oc_pin;ht_fz_pin] THEN
  GEN_TAC THEN CONV_TAC WORD_RULE);;

let ht_fz_more = new_definition
 `ht_fz_more intro stack ctx pin name env tms names types nodes s <=>
    ?p xs ptr nc. LENGTH xs < 2 EXP 64 /\ MAP val xs = ht_text name /\ ~(name = "") /\
      !u. ht_protected [(ht_oc_area stack,3146120)] s u ==>
       ht_fx_lookup ctx ptr nc env tms names types nodes u /\
       read (memory :> bytes64 (ht_fz_pin intro pin)) u = p /\
       read (memory :> bytes64 (word_add (ht_fz_pin intro pin) (word 8))) u = word(LENGTH xs) /\
       ht_input u p xs`;;

let HT_FZ_ADVANCE = prove
 (`!intro stack ctx pin name env tms names types nodes s t.
    ht_fz_more intro stack ctx pin name env tms names types nodes s /\
    ht_oc_saved stack s t ==>
    ht_fz_more intro stack ctx pin name env tms names types nodes t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_fz_more;ht_oc_saved] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`p:int64`;`xs:byte list`;`ptr:int64`;`nc:num`] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN ASM_MESON_TAC[]);;

let HT_FZ_AREA = prove
 (`!stack s t. ht_protected [(ht_visit_area stack,3145728)] s t ==>
    ht_protected [(ht_om_area stack,3146104)] s t`,
  REWRITE_TAC[ht_visit_area;ht_om_area;ht_protected;ALL] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC);;

let HT_FZ_SAVED = prove
 (`!stack s t. ht_visit_post stack s t ==> ht_om_saved stack s t`,
  REWRITE_TAC[ht_visit_post;ht_om_saved] THEN MESON_TAC[HT_FZ_AREA]);;

let HT_FZ_CODE = prove
 (`!pc stack. nonoverlapping (ht_oc_area stack,3146120) (word pc,3578) ==>
    nonoverlapping (word(pc+2497),255) (word_sub (word_sub stack (word 16)) (word 8),8) /\
    nonoverlapping (word((pc+2497)+486),417) (ht_visit_area (word_sub stack (word 16)),3145728)`,
  REWRITE_TAC[ht_oc_area;ht_visit_area;WORD_ADD] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;


let ht_fz_site_spec =
 `!intro pc entry stack ctx pin nb tb mb ptr names types nodes tms name env s t ra i tm.
    ht_oc_ready intro pc entry stack ctx pin nb tb mb ptr [] names types nodes tms s /\
    ht_fz_more intro stack ctx pin name env tms names types nodes s /\
    ht_oc_push_frame stack s t /\ read RBX s = ctx /\
    read (memory :> bytes64 (word_sub stack (word 16))) t = ra /\ ht_slot tms i tm ==>
    ?p xs symbols nc. LENGTH xs < 2 EXP 64 /\ MAP val xs = ht_text name /\ ~(name = "") /\
      ht_fx_site (pc+2497) (word_sub stack (word 16)) ra ctx (ht_fz_pin intro pin) p xs i tm
         nb tb mb names types nodes symbols nc env tms t`;;

let HT_FZ_SITE = prove
 (ht_fz_site_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_oc_ready;ht_fz_more;ALL] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_OC_PUSH_KEEP) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_FZ_CODE) THEN
  MAP_EVERY EXISTS_TAC [`p:int64`;`xs:byte list`;`ptr':int64`;`nc:num`] THEN
  ASM_REWRITE_TAC[ht_fx_site] THEN X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC (MATCH_MP HT_OC_RESTORE (MATCH_MP HT_FZ_AREA h))) THEN
  SUBGOAL_THEN `ht_protected [(ht_oc_area stack,3146120)] s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_OC_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_SIMP_TAC[HT_FZ_AREA];ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `ht_protected [(ht_oc_area stack,3146120)] s u`) o SPEC `u:x86state`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_FX_PARTS) THEN
  ASM_SIMP_TAC[ht_fx_data]);;
