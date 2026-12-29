(* The list decoder writes absolute slot numbers in physical order.
   The logical substitution pairs have the replacement first. *)
needs "../outer-proof/sbind.ml";;

let ht_sb_input = new_recursive_definition list_RECURSION
 `(ht_sb_input tms p [] s <=> T) /\
  (ht_sb_input tms p (CONS (q:term#term) il) s <=>
     (?i j. ht_slot tms i (SND q) /\ ht_slot tms j (FST q) /\
        read (memory :> bytes64 p) s = word i /\
        read (memory :> bytes64 (word_add p (word 8))) s = word j) /\
     ht_sb_input tms (word_add p (word 16)) il s)`;;

let ht_sb_input_spec =
 `!ps il tms p s. ht_pair_slots tms ps il /\
    ht_arena p (REVERSE (MAP word (ht_pair_ids ps))) s ==>
    LENGTH il = LENGTH ps /\ ht_sb_input tms p il s`;;

let ht_sb_ready = new_definition
 `ht_sb_ready wire slots cache named types nodes tms s <=>
    ht_codes types /\ LENGTH tms < 2 EXP 64 /\
    !i t. ht_slot tms i t ==>
      ?x key u.
        read (memory :> bytes64 (ht_cell slots i)) s = x /\
        read (memory :> bytes64 (ht_key_addr wire (word_ushr x 32))) s = key /\
        read (memory :> bytes32 (word_add cache (word(4 * val(word_ushr x 32))))) s = u /\
        ht_wt t /\ types (val (word_zx (word_zx x:int32):int64)) (typeof t) /\
        ht_named_id named t = val(word_ushr x 32) /\
        nodes (val(word_zx u:int64)) (ht_localize t []) /\
        (word_ushr key 62 = word 0 ==> ?a ty. t = Var a ty)`;;

let ht_sb_elements_spec =
 `!ps il tms p s. ht_pair_slots tms ps il /\
    (!i. i < LENGTH(ht_pair_ids ps) ==>
         read (memory :> bytes64 (word_add p (word(8*i)))) s = word(EL i (ht_pair_ids ps))) ==>
    LENGTH il = LENGTH ps /\ ht_sb_input tms p il s`;;

let HT_SB_ELEMENTS = prove
 (ht_sb_elements_spec,
  REWRITE_TAC[ht_pair_slots] THEN LIST_INDUCT_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[ALL2;LENGTH;ht_pair_ids;ht_sb_input] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "read")) THEN
  SUBGOAL_THEN `(?i j. ht_slot tms i (SND (a0:term#term)) /\ ht_slot tms j (FST a0) /\
        read (memory :> bytes64 p) s = word i /\
        read (memory :> bytes64 (word_add p (word 8))) s = word j)` ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`FST(h:num#num)`;`SND(h:num#num)`] THEN
    USE_THEN "read" (fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `SUC 0` th)) THEN
    REWRITE_TAC[LT_0;LT_SUC;EL;HD;TL;MULT_CLAUSES;WORD_ADD_0;
                    ARITH_RULE `8*SUC 0=8`] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SUC_INJ] THEN FIRST_ASSUM (fun th -> MATCH_MP_TAC
    (SPECL [`a1:(term#term)list`;`tms:term list`;`word_add p (word 16):int64`;`s:x86state`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REMOVE_THEN "read" (MP_TAC o SPEC `SUC(SUC i)`) THEN
  ASM_REWRITE_TAC[LT_SUC;EL;TL;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
      ARITH_RULE `8*SUC(SUC i) = 16 + 8*i`]);;

let HT_SB_INPUT = prove
 (ht_sb_input_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(SPEC_ALL HT_SB_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:int64`;`0`;`ht_pair_ids ps`;`s:x86state`;`i:num`] HT_INTERVAL_GET) THEN
  ASM_REWRITE_TAC[ht_interval;ADD_CLAUSES;MULT_CLAUSES;WORD_ADD_0]);;

let ht_sb_cache_spec =
 `!named names types nodes ts ks cache wire p cap base tbl masks s i a.
    ht_project_live p cap base tbl masks cache wire named types ts nodes ks (LENGTH ts) s /\
    ht_dag names types named ts /\ cap < 2 EXP 31 /\ named i a ==>
    nodes (val(word_zx (read (memory :> bytes32 (word_add cache (word(4*i)))) s):int64))
          (ht_localize a [])`;;

let ht_sb_ready_spec =
 `!wire slots cache named types nodes tms s names ts ks p cap base tbl masks nb tb ws.
    ht_goal_graph nb tb wire names types named s /\ ht_dag names types named ts /\
    ht_project_live p cap base tbl masks cache wire named types ts nodes ks (LENGTH ts) s /\
    cap < 2 EXP 31 /\ ht_entries (ht_reference types named) tms ws /\
    ht_arena slots ws s /\ LENGTH tms < 2 EXP 64
    ==> ht_sb_ready wire slots cache named types nodes tms s`;;

let HT_SB_CACHE = prove
 (ht_sb_cache_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_project_live;ht_mstore;ht_dictionary;HT_DAG_GRAPH] THEN
  STRIP_TAC THEN SUBGOAL_THEN `0 < i /\ i <= LENGTH(ts:int64 list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND];ALL_TAC] THEN
  UNDISCH_TAC `ht_cache named nodes cache (LENGTH(ts:int64 list)) s` THEN
  REWRITE_TAC[ht_cache] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:term`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `j < 2 EXP 32` ASSUME_TAC THENL
   [SUBGOAL_THEN `j <= LENGTH(ks:int64 list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_GRAPH_BOUND];ASM_ARITH_TAC];ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD_ZX;DIMINDEX_32;DIMINDEX_64;ARITH_RULE `32 <= 64`;VAL_WORD;MOD_LT]);;

let HT_SB_READY = prove
 (ht_sb_ready_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let graph = ASSUME `ht_goal_graph nb tb wire names types named s` in
  let dag = ASSUME `ht_dag names types named ts` in
  let slot = `read (memory :> bytes64 (ht_cell slots i)) s` in
  let id = mk_icomb(mk_icomb(`word_ushr:int64->num->int64`,slot),`32`) in
  let key = `read (memory :> bytes64 (ht_key_addr wire (word_ushr
      (read (memory :> bytes64 (ht_cell slots i)) s) 32))) s` in
  let cacheval = `read (memory :> bytes32 (word_add cache (word(4 * val(word_ushr
      (read (memory :> bytes64 (ht_cell slots i)) s) 32))))) s` in
  let codes = CONJUNCTS (REWRITE_RULE[ht_dag] dag) in
  ASSUME_TAC(el 1 codes) THEN ASSUME_TAC(el 2 codes) THEN
  ASM_REWRITE_TAC[ht_sb_ready] THEN MAP_EVERY X_GEN_TAC [`i:num`;`t:term`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ht_reference types named t (read (memory :> bytes64 (ht_cell slots i)) s)`
    (fun h -> ASSUME_TAC(MATCH_MP HT_GOAL_ROOT (CONJ graph h)) THEN
              ASSUME_TAC(MATCH_MP HT_GOAL_TYPE_ROOT (CONJ graph h))) THENL
   [REWRITE_TAC[ht_cell] THEN MATCH_MP_TAC HT_SLOT_READ THEN
    MAP_EVERY EXISTS_TAC [`tms:term list`;`ws:int64 list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [slot;key;cacheval] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[HT_WT] THEN MATCH_MP_TAC HT_DAG_WT THEN
    MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;
      `named:num->term->bool`;`ts:int64 list`;mk_icomb(`val:int64->num`,id)] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_NAMED_ID THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_SB_CACHE THEN MAP_EVERY EXISTS_TAC [`named:num->term->bool`;
      `names:num->string->bool`;`types:num->type->bool`;`ts:int64 list`;`ks:int64 list`;
      `wire:int64`;`p:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN SUBGOAL_THEN (list_mk_comb(`ht_key`,[`names:num->string->bool`;
      `types:num->type->bool`;`named:num->term->bool`;key;`t:term`])) ASSUME_TAC THENL
     [MATCH_MP_TAC HT_VIEW_KEY THEN MAP_EVERY EXISTS_TAC [`nb:int64`;`tb:int64`;`wire:int64`;
         `s:x86state`;id] THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[HT_KEY_VAR]]]);;
