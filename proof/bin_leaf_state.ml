(* The header, graph and code stay fixed. Only the match call can
   change the book. Its epoch test must succeed before a value is used. *)
needs "../../proof/bin_leaf_frame.ml";;

let ht_lf_state = new_definition
 `ht_lf_state pc stack nodes nt base ctx work es bits table limit leaf n p g var s t <=>
    ht_lf_space pc stack nodes nt base ctx work /\
    ht_bin_leaves leaf /\ ht_mt_variables bits leaf /\ ht_bin_labels (ht_bin_live 1 n p) g var /\
    bytes_loaded t (word pc) ht_bin_leaf_mc /\ ht_lf_header base ctx work t /\
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt t) /\
    ht_bin_preserve (ht_lf_writes stack ctx work) s t`;;

let HT_LF_STATE = prove
 (`!pc stack nodes nt base ctx work es bits table limit leaf n p g var s t u ws.
    ht_lf_state pc stack nodes nt base ctx work es bits table limit leaf n p g var s t /\
    ht_bin_preserve ws t u /\ ht_lf_sub stack ctx work ws
    ==> ht_lf_state pc stack nodes nt base ctx work es bits table limit leaf n p g var s u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_lf_state;ht_lf_sub] THEN STRIP_TAC THEN
  ht_mt_reg `ht_lf_space` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_lf_space;ALLPAIRS]) THEN
  SUBGOAL_THEN `ht_bin_preserve (ht_lf_writes stack ctx work) t u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BIN_PRESERVE_MORE THEN EXISTS_TAC `ws:(int64#num)list` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_BIN_CODE THEN MAP_EVERY EXISTS_TAC [`ws:(int64#num)list`;`t:x86state`] THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN `ALL (nonoverlapping (word_sub (base:int64) (word 16),8)) ws /\
                  ALL (nonoverlapping (word_sub (base:int64) (word 8),8)) ws` STRIP_ASSUME_TAC THENL
     [ht_mt_reg `ht_lf_space` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_lf_space;ALLPAIRS;ht_lf_writes;ALL]) THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[ht_lf_writes;ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    MP_TAC (MATCH_MP HT_BIN_OUTSIDE (ASSUME `ht_bin_preserve ws t u`)) THEN
    REWRITE_TAC[ht_bin_outside] THEN STRIP_TAC THEN
    ht_mt_reg `ht_lf_header` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_lf_header]) THEN
    ASM_SIMP_TAC[ht_lf_header];
    MATCH_MP_TAC HT_BIN_GRAPH_FRAME THEN MAP_EVERY EXISTS_TAC [`ws:(int64#num)list`;`t:x86state`] THEN
    ASM_SIMP_TAC[ALLPAIRS];
    MATCH_MP_TAC HT_BIN_PRESERVE_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;

let HT_LF_SAVED = prove
 (`!stack nodes nt base i j ws t u.
    ht_lf_saved stack nodes nt base i j t /\ ht_bin_preserve ws t u /\ ht_lf_saved_space stack ws
    ==> ht_lf_saved stack nodes nt base i j u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\a:int64. ALL (nonoverlapping (a,8)) ws)
    [word_sub stack (word 8);word_sub stack (word 16);word_sub stack (word 24);
     word_sub stack (word 32);word_sub stack (word 40)]` MP_TAC THENL
   [REWRITE_TAC[ALL] THEN UNDISCH_TAC `ht_lf_saved_space stack ws` THEN
    SPEC_TAC (`ws:(int64#num)list`,`ws:(int64#num)list`) THEN MATCH_MP_TAC list_INDUCT THEN
    REWRITE_TAC[ht_lf_saved_space;ALL;FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    FIRST [NONOVERLAPPING_TAC;ASM_MESON_TAC[]];
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_lf_saved]) THEN ASM_SIMP_TAC[ht_lf_saved]]);;

let HT_LF_CELL = prove
 (`!ctx st mask c s i. ht_mm_mem ctx st mask c s /\ val i < 134217728 ==>
    read (memory :> bytes32 (word_add ctx (word 24))) s = st /\
    (read (memory :> bytes32 (ht_mm_slot ctx i 0)) s = st <=> ~(ht_mb_map c i = word 0)) /\
    (~(ht_mb_map c i = word 0) ==>
       read (memory :> bytes32 (ht_mm_slot ctx i 4)) s = ht_mb_map c i)`,
  REWRITE_TAC[ht_mm_mem;ht_mm_cell] THEN MESON_TAC[]);;

let HT_LF_PRESENT = prove
 (`!es bits mask live g c i.
    ht_mb_valid es bits mask live g c /\ ~(ht_mb_map c i = word 0)
    ==> live (ht_mb_map c i)`,
  REWRITE_TAC[ht_mb_valid] THEN MESON_TAC[]);;

let ht_lf_args = [`pc:num`;`stack:int64`;`nodes:int64`;`nt:int64`;`base:int64`;
    `ctx:int64`;`work:int64`];;
let ht_lf_theory =
   [`es:ht_plain_entry list`;`bits:string->ht_plain_type->num`;`table:int32->ht_plain_type`;
    `limit:num`;`leaf:int32->ht_plain_tm->int32->int32->int32->int64->bool`;
    `n:num`;`p:num`;`g:int32->ht_plain_tm`;`var:string->ht_plain_type->int32`];;
let ht_lf_state_tac t =
  FIRST_ASSUM (fun th ->
    let h,args = strip_comb(concl th) in
    if h = `ht_lf_state` && last args = t then
      STRIP_ASSUME_TAC(REWRITE_RULE[ht_lf_state] th)
    else failwith "ht_lf_state_tac");;

let ht_lf_context t =
  ht_lf_state_tac t THEN HT_BIN_HAVE HT_LF_AREAS THEN HT_BIN_HAVE HT_LF_KEEP THEN
  STRIP_ASSUME_TAC(SPECL [`stack:int64`;`ctx:int64`;`work:int64`] HT_LF_SUB);;

let ht_lf_next t u =
  HT_BIN_HAVE (INST [t,`t:x86state`;u,`u:x86state`] (SPEC_ALL HT_LF_STATE)) THEN
  ht_lf_state_tac u;;

let ht_lf_book t u =
  HT_BIN_HAVE (INST [t,`s:x86state`;u,`t:x86state`] (SPEC_ALL HT_MM_MEM_KEEP));;

let ht_lf_saved_tac t u =
  HT_BIN_HAVE (INST [t,`t:x86state`;u,`u:x86state`] (SPEC_ALL HT_LF_SAVED));;

let ht_lf_parts t =
  STRIP_ASSUME_TAC(MATCH_MP (SPECL [`pc:num`;t] HT_LF_PARTS)
    (ASSUME (subst [t,`s:x86state`] `bytes_loaded s (word pc) ht_bin_leaf_mc`)));;
