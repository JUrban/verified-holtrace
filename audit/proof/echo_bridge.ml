(* The first auxiliary descriptor spans the actual boundary. All other
   descriptors share the word buffers used in the fast engine. *)
(* scripts/wide.py selects goals_sound.ml here for holtrace-goals. *)
needs "../../proof/goals_sound.ml";;
needs "../../proof/echo_program.ml";;
needs "../../proof/scale_bridge.ml";;

let ht_echo_entry = new_definition
 `ht_echo_entry pc ip r l d t f n gs bs extra a ctx ra ptr ws axs vr vectors s <=>
    rq_native_entry pc r l d t f n gs
        (CONS (ht_echo_edge bs extra) (CONS (ht_sheet val 2 bs) (ht_scale_files (read memory s) ptr ws axs vectors))) s /\
    ht_echo_image (rq_decode_row (word t) (read memory s)) /\
    read RBX s = a /\ read R12 s = word(LENGTH (APPEND (bs:byte list) extra)) /\ read R13 s = ctx /\
    rq_get (read memory s) (r+16) = word ip /\
    ht_sg_goal ctx ptr ws s /\ ht_xa_views ctx axs s /\ ht_td_vectors vr vectors s /\
    (!u. ht_scale_fixed r l d s u ==>
       bytes_loaded u (word ip) ht_scale_relay_mc /\
       read (memory :> bytes64 (word (r+24))) u = ra)`;;

let ht_echo_ready = new_definition
 `ht_echo_ready gs bs extra ws axs vectors count src qs plan <=>
    val(count:int64) = LENGTH qs + 1 /\
    ht_echo_guard (MAP val (gs:byte list)) (MAP val (bs:byte list)) (MAP val (extra:byte list)) qs src plan /\
    MAP val (ws:int16 list) = ht_expected_term ht_echo_goal /\
    ht_xa_vectors axs = MAP ht_expected_term ht_flt_axioms /\
    ht_td_words vectors = MAP ht_anchor_words (REVERSE plan)`;;

let HT_ECHO_EDGE = prove
 (`!bs xs:byte list. MAP val (ht_echo_edge bs xs) = ht_echo_edge (MAP val bs) (MAP val xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_echo_edge;MAP_EQ_NIL] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[MAP;CONS_11] THEN
  SUBGOAL_THEN `LENGTH (bs:byte list) - 1 < LENGTH bs` ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[GSYM LENGTH_EQ_NIL]) THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[LAST_EL;EL_MAP;LENGTH_MAP;MAP_EQ_NIL]]);;

let HT_ECHO_READY = prove
 (`!gs bs extra ctx ptr ws axs vr vectors count s n.
    ht_sg_goal ctx ptr ws s /\ ht_xa_views ctx axs s /\ ht_td_vectors vr vectors s /\
    val(count:int64) = n+1 /\
    ht_sheet_gate (MAP val (gs:byte list))
      (MAP (MAP val) (CONS (ht_echo_edge bs extra) (CONS (ht_sheet val 2 bs) (ht_scale_files (read memory s) ptr ws axs vectors)))) = SOME n
    ==> ?src qs plan. ht_echo_ready gs bs extra ws axs vectors count src qs plan`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAP;HT_ECHO_EDGE;HT_SHEET_MAP] THEN STRIP_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `src:ht_entry list` (X_CHOOSE_THEN `qs:term list`
    (X_CHOOSE_THEN `plan:ht_entry list` STRIP_ASSUME_TAC)) o
    MATCH_MP HT_ECHO_GATE) THEN
  MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`qs:term list`;`plan:ht_entry list`] THEN
  ASM_REWRITE_TAC[ht_echo_ready] THEN MATCH_MP_TAC HT_SCALE_FIELDS THEN
  MP_TAC (SPECL [`ctx:int64`;`ptr:int64`;`ws:int16 list`;`axs:num->int64#int16 list`;
                 `vr:int64`;`vectors:(int64#int16 list)list`;`s:x86state`] HT_SCALE_VIEWS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let HT_ECHO_BRIDGE = prove
 (`!pc ip r l d t f n gs bs extra a ctx ra ptr ws axs vr vectors s Q.
    ht_echo_entry pc ip r l d t f n gs bs extra a ctx ra ptr ws axs vr vectors s /\
    (!v. read RIP v = ra /\ read RSP v = word_add (word(r+24)) (word 8) /\
         read RAX v = word 0 ==> Q v) /\
    (!v count src qs plan. ht_scale_fixed r l d s v /\
         ht_scale_next ip r a (APPEND bs extra) ctx count v /\
         ht_echo_ready gs bs extra ws axs vectors count src qs plan ==>
         eventually x86 Q v)
    ==> eventually x86 Q s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_echo_entry] THEN STRIP_TAC THEN
  SUBGOAL_THEN `r+24 < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [rq_native_entry]) THEN
    REWRITE_TAC[rq_layout] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC (SPEC `s:x86state` (REWRITE_RULE[ensures] (SPECL
    [`pc:num`;`r:num`;`l:num`;`d:num`;`t:num`;`f:num`;`n:num`;`gs:byte list`;
     `CONS (ht_echo_edge bs extra) (CONS (ht_sheet val 2 bs) (ht_scale_files (read memory s) ptr ws axs vectors))`] HT_ECHO_FRONT))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ht_scale_then THEN
  X_GEN_TAC `u:x86state` THEN BETA_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    ASSUME_TAC(MATCH_MP HT_SCALE_STABLE (CONJ (ASSUME `r+24 < 2 EXP 64`) th)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[rq_restored;rq_saved_regs;PAIR_EQ] th))) THEN
  MATCH_MP_TAC (SPECL [`ip:num`;`r:num`;`l:num`;`d:num`;`s:x86state`;`u:x86state`;
    `a:int64`;`APPEND bs extra:byte list`;`ctx:int64`;`ra:int64`;`Q:x86state->bool`] HT_SCALE_AFTER) THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `ht_scale_fixed r l d s u`) o
    SPEC `u:x86state`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `v:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o check (is_disj o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?src qs plan. ht_echo_ready gs bs (extra:byte list) ws axs vectors (read RAX u) src qs plan`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_ECHO_READY THEN MAP_EVERY EXISTS_TAC
      [`ctx:int64`;`ptr:int64`;`vr:int64`;`s:x86state`;`k:num`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM (MATCH_MP_TAC o SPECL
       [`v:x86state`;`read RAX u`;`src:ht_entry list`;`qs:term list`;`plan:ht_entry list`]) THEN
    ASM_REWRITE_TAC[]]);;
