(* The driver starts with empty heads, no precomputed projections and no
   checked claims. The validator must reestablish the link on success. *)
needs "../../proof/projection_queue.ml";;

let ht_projection_blank = new_definition
 `ht_projection_blank (p,cap,base,tbl,masks,cache,wire,limit:num) s <=>
    read (memory :> bytes64 p) s = base /\
    read (memory :> bytes64 (word_add p (word 8))) s = word 0 /\
    read (memory :> bytes64 (word_add p (word 16))) s = word cap /\
    read (memory :> bytes64 (word_add p (word 24))) s = tbl /\
    read (memory :> bytes64 (word_add p (word 32))) s = masks /\
    read (memory :> bytes64 (word_add p (word 40))) s = cache /\
    read (memory :> bytes64 (word_add p (word 48))) s = word 0 /\
    read (memory :> bytes64 (word_add p (word 56))) s = wire /\
    ht_clear_heads tbl s`;;

let HT_PROJECTION_EMPTY = prove
 (`!pool s. ht_projection_blank pool s ==>
     ht_projection pool (\i:num x:type. F) (\i:num x:term. F) s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_projection_blank;ht_clear_heads;ht_projection] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [REWRITE_TAC[ht_codes];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`\i:num x:ht_local. F`;`[]:int64 list`;`0`] THEN
  ASM_REWRITE_TAC[ht_mstore;HT_GRAPH_EMPTY;ht_mmasks;HT_DICTIONARY_EMPTY;LENGTH;LE_0;
                  HT_PLAIN_PREFIX_EMPTY;HT_CACHE_EMPTY;ARITH_RULE `~(0 < i /\ i <= 0)`]);;

let HT_LINK_INITIAL = prove
 (`!pool layout classes s.
    ht_blank layout classes s /\ ht_projection_blank pool s ==> ht_linked pool layout [] [] s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_linked] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`\i:num x:type. F`;`\i:num x:term. F`] THEN
  ASM_MESON_TAC[HT_KNOWN_EMPTY;HT_BLANK;HT_PROJECTION_EMPTY]);;

let ht_link_state = new_definition
 `ht_link_state pool pc stack layout classes areas cells ends room limit code keep =
     ht_ready pc stack layout classes
       (ht_queue_aux layout pc areas (ht_link_aux pool layout
         (ht_proof_aux (FST layout) pc cells ends room limit code))) keep`;;

let HT_LINK_STATE = prove
 (`!pool pc stack layout classes areas cells ends room limit code keep a bs st s.
    ht_link_state pool pc stack layout classes areas cells ends room limit code keep a bs st s <=>
    ht_check_state pc stack layout classes areas cells ends room limit code keep a bs st s /\
    ht_linked pool layout (FST st) (FST(SND st)) s`,
  REWRITE_TAC[ht_link_state;ht_check_state;HT_READY_PARTS;ht_queue_aux;ht_link_aux;FST;SND] THEN
  MESON_TAC[]);;

let HT_LINK_FALLBACK = prove
 (`!pool pc stack layout classes areas cells ends room limit code keep.
    ht_space layout /\ (!s t. read memory t = read memory s ==> keep s ==> keep t) /\
    ht_t_contract pc stack (FST layout)
      (ht_link_state pool pc stack layout classes areas cells ends room limit code keep) keep ==>
    ht_claim_contract T pc stack (FST layout)
      (ht_link_state pool pc stack layout classes areas cells ends room limit code keep)
      keep ht_beta_sequent`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_CHECK_FALLBACK_WITH THEN
  MAP_EVERY EXISTS_TAC [`classes:int64`;`areas:(int64#num)list`;`cells:int64`;`ends:int64`;
    `room:num`;`limit:num`;`code:byte list`] THEN
  ASM_REWRITE_TAC[HT_LINK_STATE] THEN MESON_TAC[]);;

let ht_link_prefix_spec =
 `!pool areas bs a pc stack ra b x y layout classes cells ends room limit code.
    ht_queue_boot a bs layout pc stack classes areas /\
    ht_proof_place layout pc stack cells ends room limit code /\
    ht_link_place pool layout stack /\
    ht_t_contract pc (word_sub stack (word 24)) (FST layout)
      (ht_link_state pool pc (word_sub stack (word 24)) layout classes areas cells ends room limit code (ht_drive_saved stack ra b x y))
      (ht_drive_saved stack ra b x y)
    ==> hoare x86
      (\s. ht_drive_begin a bs pc stack ra b x y (FST layout) s /\
           ht_static pc classes s /\ ht_blank layout classes s /\
           bytes_loaded s (word(pc+4904)) ht_fixed_mc /\
           read (memory :> bytes64 (word_add (FST layout) (word 152))) s = word 0 /\
           read (memory :> bytes64 (word_add (FST layout) (word 176))) s = word 0 /\
           ht_claims_blank (FST layout) pc cells ends room limit code s /\ ht_projection_blank pool s)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\ ht_set_check (MAP val bs) = SOME ht_beta_sequent /\
            ht_derives (FST ht_beta_sequent) (SND ht_beta_sequent)))`;;

let HT_LINK_PREFIX = prove
 (ht_link_prefix_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "boot")
   (CONJUNCTS_THEN2 (LABEL_TAC "place")
    (CONJUNCTS_THEN2 (LABEL_TAC "link") (LABEL_TAC "claim")))) THEN
  W(fun (asl,_) ->
    let boot = assoc "boot" asl and claim = assoc "claim" asl in
    let space = CONJUNCT1(REWRITE_RULE[ht_place]
      (CONJUNCT1(CONJUNCT2(CONJUNCT1(REWRITE_RULE[ht_queue_boot;ht_boot] boot))))) in
    let pending = MATCH_MP HT_LINK_PENDING (CONJ (assoc "place" asl) (assoc "link" asl)) in
    let saved = SPECL [`stack:int64`;`ra:int64`;`b:int64`;`x:int64`;`y:int64`] HT_CHECK_SAVED in
    let fallback = REWRITE_RULE[ht_link_state;ht_beta_sequent]
      (MATCH_MP HT_LINK_FALLBACK (end_itlist CONJ [space;saved;claim])) in
    MP_TAC (MATCH_MP HT_QUEUE_SET_SOUND (end_itlist CONJ [boot;pending;fallback]))) THEN
  REWRITE_TAC[hoare;ht_beta_sequent;FST;SND] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ht_link_aux;HT_PROOF_INITIAL;ht_initial;FST;SND] THEN
  ASM_MESON_TAC[HT_LINK_INITIAL;HT_PROOF_INITIAL;ht_initial]);;
