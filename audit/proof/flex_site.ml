(* The equation call writes a single return address in the workspace.
   Later the closure traversal can use the entire same workspace. *)
needs "../../proof/flex_call.ml";;

let HT_FX_SMALL = prove
 (`!stack s t. ht_fx_call stack s t ==> ht_visit_post stack s t`,
  REWRITE_TAC[ht_fx_call;ht_visit_post;ht_visit_area;ht_claim_regs] THEN HT_PROTECT_TAC);;

let HT_FX_NO_WRITE = prove
 (`!stack s t. ht_dh_post s t ==> ht_visit_post stack s t`,
  REWRITE_TAC[ht_dh_post] THEN MESON_TAC[HT_VISIT_BEFORE]);;

let ht_fx_data = new_definition
 `ht_fx_data pc stack ra ctx pin p xs i tm nb tb mb names types nodes ptr nc env tms s <=>
    bytes_loaded s (word pc) ht_flex_mc /\ bytes_loaded s (word(pc+255)) ht_defeq_mc /\
    bytes_loaded s (word(pc+486)) ht_seal_mc /\ read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 pin) s = p /\
    read (memory :> bytes64 (word_add pin (word 8))) s = word(LENGTH xs) /\ ht_input s p xs /\
    read (memory :> bytes64 ctx) s = nb /\
    read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
    read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
    ht_goal_graph nb tb mb names types nodes s /\
    nodes (val(word_ushr (ht_og_slot ctx i s) 32)) tm /\
    ht_fx_lookup ctx ptr nc env tms names types nodes s`;;

let ht_fx_site = new_definition
 `ht_fx_site pc stack ra ctx pin p xs i tm nb tb mb names types nodes ptr nc env tms s <=>
    nonoverlapping (word pc,255) (word_sub stack (word 8),8) /\
    nonoverlapping (word(pc+486),417) (ht_visit_area stack,3145728) /\
    read RBX s = ctx /\
    (!u. ht_protected [(ht_visit_area stack,3145728)] s u ==>
       ht_fx_data pc stack ra ctx pin p xs i tm nb tb mb names types nodes ptr nc env tms u)`;;

let HT_FX_ADVANCE = prove
 (`!pc stack ra ctx pin p xs i tm nb tb mb names types nodes ptr nc env tms s t.
    ht_fx_site pc stack ra ctx pin p xs i tm nb tb mb names types nodes ptr nc env tms s /\
    ht_visit_post stack s t ==>
    ht_fx_site pc stack ra ctx pin p xs i tm nb tb mb names types nodes ptr nc env tms t`,
  REWRITE_TAC[ht_fx_site;ht_visit_post;ht_claim_regs] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN ASM_MESON_TAC[]);;

let HT_FX_READ = prove
 (`!pc stack ra ctx pin p xs i tm nb tb mb names types nodes ptr nc env tms s.
    ht_fx_site pc stack ra ctx pin p xs i tm nb tb mb names types nodes ptr nc env tms s ==>
    read RBX s = ctx /\ nonoverlapping (word pc,255) (word_sub stack (word 8),8) /\
    ht_fx_data pc stack ra ctx pin p xs i tm nb tb mb names types nodes ptr nc env tms s /\
    ht_seal_site (pc+486) stack nb tb mb names types nodes s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_fx_site;ht_seal_site] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ht_protected];
    X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `t:x86state`) THEN
    ASM_REWRITE_TAC[ht_fx_data] THEN MESON_TAC[]]);;
