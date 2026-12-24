(* The manifest checks each name before the first write. Its success
   path falls through to the body with memory and call arguments intact. *)
needs "../../proof/outer_boot.ml";;
needs "../../proof/manifest_return.ml";;

let HT_FLEX_WORDS = prove
 (`!s t. read memory t = read memory s ==> !ws ptr.
          (ht_ex_words ptr ws t <=> ht_ex_words ptr ws s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ht_ex_words;READ_COMPONENT_COMPOSE]);;

let HT_FLEX_MEMORY = prove
 (`!s t. read memory t = read memory s ==>
     (!layout classes. ht_blank layout classes t <=> ht_blank layout classes s) /\
     (!pool. ht_projection_blank pool t <=> ht_projection_blank pool s) /\
     (!ptr pin. ht_pin_fields ptr pin t <=> ht_pin_fields ptr pin s)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> ASSUME_TAC h THEN ASSUME_TAC(MATCH_MP HT_FLEX_WORDS h)) THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM;ht_blank;ht_name_fields;ht_type_fields;ht_term_fields;
    ht_clear_heads;ht_projection_blank;ht_pin_fields;ht_input;READ_COMPONENT_COMPOSE]);;

let ht_flex_entry = new_definition
 `ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc s <=>
    bytes_loaded s (word pc) ht_manifest_mc /\ read RIP s = word pc /\
    ht_outer_entry a bs (pc+114) stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc (write RIP (word(pc+114)) s)`;;

let ht_flex_fields =
 [ht_outer_entry;ht_sg_entry;ht_ev_entry;ht_suite_entry;ht_outer_blank;ht_xa_views];;

let HT_FLEX_PASS = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc s t.
    ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc s /\
    read RIP t = word(pc+114) /\ read RSP t = stack /\ ht_mf_preserved s t ==>
    ht_outer_entry a bs (pc+114) stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_flex_entry;ht_mf_preserved;ht_claim_regs] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `read memory t = read memory (write RIP (word(pc+114)) s)`
   (fun h -> ASSUME_TAC h THEN ASSUME_TAC(MATCH_MP HT_FLEX_WORDS h) THEN
      STRIP_ASSUME_TAC(MATCH_MP HT_FLEX_MEMORY h)) THENL
   [CONV_TAC (DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  let fields = ht_flex_fields @ [bytes_loaded;ht_input;ht_digits;ht_shorts;ht_ev_blank;
    ht_label_fields;ht_clear_heads;ht_sg_goal;ht_pins;READ_COMPONENT_COMPOSE] in
  FIRST_ASSUM (fun h -> if fst(dest_const(fst(strip_comb(concl h)))) = "ht_outer_entry" then MP_TAC h else failwith "field") THEN
  REWRITE_TAC fields THEN
  CONV_TAC (DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC (DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN SIMP_TAC[]);;

let HT_FLEX_READY = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc s.
    ht_flex_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc s ==>
    bytes_loaded s (word pc) ht_manifest_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RDX s = FST layout /\
    read (memory :> bytes64 (word_add (FST layout) (word 376))) s = root /\
    read (memory :> bytes64 (word_add (FST layout) (word 384))) s = word(LENGTH pins) /\
    ht_pins root pins s /\ read RBX s = b /\ read R12 s = x /\ read R13 s = y`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `read memory (write RIP (word(pc+114)) s) = read memory s`
   (STRIP_ASSUME_TAC o MATCH_MP HT_FLEX_MEMORY) THENL
   [CONV_TAC (DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN REFL_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC(ht_flex_entry::ht_pins::READ_COMPONENT_COMPOSE::ht_flex_fields) THEN
  CONV_TAC (DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN SIMP_TAC[]);;
