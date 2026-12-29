(* The read-only EOF path of the general fixed-arity driver. *)
needs "../outer-proof/goal_return.ml";;

let ht_goal_view = new_definition
 `ht_goal_view ctx tms s <=>
    LENGTH tms < 2 EXP 64 /\
    ?nb tb mb names types nodes slots ws.
       read (memory :> bytes64 ctx) s = nb /\
       read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
       read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
       read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
       ht_goal_graph nb tb mb names types nodes s /\
       ht_entries (ht_reference types nodes) tms ws /\ ht_arena slots ws s`;;

let HT_GOAL_VIEW = prove
 (`!layout us vs s. ht_space layout /\ ht_decls layout us vs s
                    ==> ht_goal_view (FST layout) vs s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_space;ht_decls;ht_names_store;ht_types_store;ht_terms_store;
      ht_name_fields;ht_type_fields;ht_term_fields;ht_dictionary;ht_goal_view;FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_entries] o
       check (fun th -> can (term_match [] `ht_entries (ht_reference types nodes) vs tms`) (concl th))) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[UNWIND_THM1;UNWIND_THM2;RIGHT_EXISTS_AND_THM] THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ht_goal_graph] THEN
    ASSUM_LIST (MAP_EVERY ASSUME_TAC o mapfilter (MATCH_MP HT_STORAGE_READS)) THEN
    MAP_EVERY EXISTS_TAC [`ns:int64 list`;`ks:int64 list`;`ts:int64 list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    EXISTS_TAC `tms:int64 list` THEN ASM_REWRITE_TAC[]]);;

let ht_proof_store = new_definition
 `ht_proof_store ctx cells ends room limit tms db s <=>
    room <= 2 EXP 61 /\ limit < 2 EXP 61 /\ LENGTH db <= limit /\
    read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
    read (memory :> bytes64 (word_add ctx (word 192))) s = word room /\
    read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
    read (memory :> bytes64 (word_add ctx (word 208))) s = word limit /\
    ?used. used <= room /\ ht_archive cells ends used tms db s`;;

let ht_at_end = new_definition
 `ht_at_end pc stack ctx ra tms db s <=>
    bytes_loaded s (word pc) ht_target_mc /\ read RSP s = stack /\
    read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word(LENGTH db) /\
    ht_goal_view ctx tms s /\
    ?cells ends room limit. ht_proof_store ctx cells ends room limit tms db s`;;

let HT_AT_END_MEMORY = prove
 (`!pc stack ctx ra tms db s t. read RSP t = read RSP s /\ read memory t = read memory s /\
      ht_at_end pc stack ctx ra tms db s ==> ht_at_end pc stack ctx ra tms db t`,
  REWRITE_TAC[ht_at_end;ht_proof_store;ht_archive;ht_boundary;ht_interval;ht_goal_view;
              ht_goal_graph;ht_key_reads;ht_arena;bytes_loaded;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN ASM_REWRITE_TAC[]);;

let HT_END_FRAME = prove
 (`!s t. (MAYCHANGE [RIP;RDI;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
          ==> read RSP t = read RSP s /\ read memory t = read memory s`,
  HT_READ_FRAME_TAC);;

