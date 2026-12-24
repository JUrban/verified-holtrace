needs "../../proof/outer_install.ml";;
needs "../../proof/outer_vectors.ml";;

let ht_outer_ax_start_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_read_place a bs pc stack layout classes root pins /\
    ht_xa_place (word_sub (word_sub stack (word 24)) (word 8)) (FST layout) axs /\
    ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s ==>
    LENGTH xs < 2 EXP 64 /\ LENGTH more < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\
    read (memory :> bytes64 (word_add (FST layout) (word 128))) s = word(LENGTH tms) /\
    (read (memory :> bytes64 (word_add (FST layout) (word 152))) s = word 0 ==> pending = NONE) /\
    ?nb tb mb names types nodes.
      ht_xa_set (pc+15185) (pc+6691) (word_sub (word_sub stack (word 24)) (word 8)) (FST layout)
        nb tb mb axs names types nodes tms s`;;

let HT_OUTER_AX_START = prove
 (ht_outer_ax_start_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_read_place;ht_outer_arrived;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OUTER_DATA) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[HT_OUTER_SPLIT;ht_outer_extra;ht_outer_fixed;ht_outer_position]
      (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_run`) h))) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_landing]
      (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_landing`) h))) THEN
  FIRST_ASSUM (fun h ->
    ASSUME_TAC (CONJUNCT1(MATCH_MP HT_OUTER_STASH h)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[HT_OUTER_VIEW;ht_outer_base;ht_static] h)) THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun d ->
    STRIP_ASSUME_TAC (MATCH_MP HT_TERM_COUNT (CONJ p d)))) THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun q ->
    STRIP_ASSUME_TAC(MATCH_MP HT_OUTER_CURSOR (CONJ p q)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SG_STORES) THEN
  FIRST_ASSUM (fun h -> ASSUME_TAC(REWRITE_RULE[ht_sg_equipped]
    (CONJUNCT1(CONJUNCT2(CONJUNCT2(REWRITE_RULE[ht_outer_common] h)))))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ht_drive_region] (CONJUNCT2(MATCH_MP HT_DRIVE_SMALLER (CONJ h k))))))) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_STASH_WAIT) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC (ARITH_RULE `n < 2 EXP 64 - 1 ==> n < 2 EXP 64`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  let args = [`pc:num`;`word_sub (word_sub stack (word 24)) (word 8):int64`;
    mk_var("layout",type_of ht_layout_tm);`root:int64`;el 22 ht_outer_params;`axs:num->int64#int16 list`;
    `tys:type list`;`tms:term list`;`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `s:x86state`] in
  let cmp = SPECL args HT_OUTER_PATTERNS in
  let fields = snd(strip_comb(rand(concl cmp))) in
  MAP_EVERY EXISTS_TAC (map (fun i -> el i fields) [4;5;6;8;9;10]) THEN
  MP_TAC cmp THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `pc + 6622 = (pc + 568) + 6054`]);;
