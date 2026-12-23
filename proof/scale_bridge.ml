(* Combine the two verified native stages. Until the transfer the
   proof bytes need only stay in memory, outside the front-end arena
   and its two saved words. No syntax assumption on either file. *)
needs "../../proof/scale_program.ml";;
needs "../../proof/scale_views.ml";;
needs "../../proof/scale_relay.ml";;
needs "../../proof/scale_sound.ml";;

let ht_scale_fixed = new_definition
 `ht_scale_fixed r l d s u <=>
    !a k. rq_static l d r a k ==>
      read (bytes(word a,k)) (read memory u) = read (bytes(word a,k)) (read memory s)`;;

let ht_scale_entry = new_definition
 `ht_scale_entry pc ip r l d t f n gs bs a ctx ra ptr ws axs vr vectors s <=>
    rq_native_entry pc r l d t f n gs
        (ht_scale_files (read memory s) ptr ws axs vectors) s /\
    ht_scale_image (rq_decode_row (word t) (read memory s)) /\
    read RBX s = a /\ read R12 s = word(LENGTH (bs:byte list)) /\ read R13 s = ctx /\
    rq_get (read memory s) (r+16) = word ip /\
    ht_sg_goal ctx ptr ws s /\ ht_xa_views ctx axs s /\ ht_td_vectors vr vectors s /\
    (!u. ht_scale_fixed r l d s u ==>
       bytes_loaded u (word ip) ht_scale_relay_mc /\
       read (memory :> bytes64 (word (r+24))) u = ra)`;;

let ht_scale_next = new_definition
 `ht_scale_next ip r a bs ctx count u <=>
    read RIP u = word(ip+579) /\ read RSP u = word(r+24) /\
    read RDI u = a /\ read RSI u = word(LENGTH (bs:byte list)) /\ read RDX u = ctx /\
    read RBX u = a /\ read R12 u = count /\ read R13 u = ctx`;;

let ht_scale_ready = new_definition
 `ht_scale_ready gs ws axs vectors count src qs g plan <=>
    val(count:int64) = LENGTH qs + 1 /\
    ht_read_spec (MAP val (gs:byte list)) = SOME(src,qs) /\
    ht_scale_guard src qs g plan /\
    MAP val (ws:int16 list) = ht_expected_term g /\
    ht_xa_vectors axs = MAP ht_expected_term ht_flt_axioms /\
    ht_td_words vectors = MAP ht_anchor_words (REVERSE plan)`;;

let HT_SCALE_FIELDS = prove
 (`!ws axs vectors g plan.
    CONS (MAP val (ws:int16 list)) (APPEND (ht_xa_vectors axs) (ht_td_words vectors)) =
    ht_scale_vectors g plan ==>
    MAP val ws = ht_expected_term g /\
    ht_xa_vectors axs = MAP ht_expected_term ht_flt_axioms /\
    ht_td_words vectors = MAP ht_anchor_words (REVERSE plan)`,
  REWRITE_TAC[ht_scale_vectors;ht_xa_vectors;ht_flt_axioms;MAP;APPEND;CONS_11] THEN
  MESON_TAC[]);;

let HT_SCALE_READY = prove
 (`!gs ctx ptr ws axs vr vectors count s n.
    ht_sg_goal ctx ptr ws s /\ ht_xa_views ctx axs s /\ ht_td_vectors vr vectors s /\
    val(count:int64) = n+1 /\
    ht_scale_gate (MAP val (gs:byte list))
      (MAP (MAP val) (ht_scale_files (read memory s) ptr ws axs vectors)) = SOME n
    ==> ?src qs g plan. ht_scale_ready gs ws axs vectors count src qs g plan`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `src:ht_entry list` (X_CHOOSE_THEN `qs:term list`
    (X_CHOOSE_THEN `g:term` (X_CHOOSE_THEN `plan:ht_entry list` STRIP_ASSUME_TAC))) o
    MATCH_MP HT_SCALE_GATE) THEN
  MAP_EVERY EXISTS_TAC [`src:ht_entry list`;`qs:term list`;`g:term`;`plan:ht_entry list`] THEN
  ASM_REWRITE_TAC[ht_scale_ready] THEN MATCH_MP_TAC HT_SCALE_FIELDS THEN
  MP_TAC (SPECL [`ctx:int64`;`ptr:int64`;`ws:int16 list`;`axs:num->int64#int16 list`;
                 `vr:int64`;`vectors:(int64#int16 list)list`;`s:x86state`] HT_SCALE_VIEWS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let HT_SCALE_STABLE = prove
 (`!r l d s u. r+24 < 2 EXP 64 /\ rq_restored r l d s u ==>
    ht_scale_fixed r l d s u`,
  REWRITE_TAC[ht_scale_fixed;rq_restored] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RQ_STATIC_READ THEN MAP_EVERY EXISTS_TAC
    [`l:num`;`d:num`;`r:num`;`read RBX s`;`read RBP s`] THEN ASM_REWRITE_TAC[]);;

let HT_SCALE_CONTINUE = prove
 (`!s P Q. eventually x86 P s ==> (!u. P u ==> eventually x86 Q u) ==> eventually x86 Q s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM EVENTUALLY_IMP_EVENTUALLY] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let ht_scale_then ev =
  match strip_comb(concl ev) with
  | _,[step;p;s] when step = `x86` ->
      MATCH_MP_TAC (MATCH_MP (SPECL [s;p;`Q:x86state->bool`] HT_SCALE_CONTINUE) ev)
  | _ -> failwith "expected an x86 continuation";;

let HT_SCALE_AFTER = prove
 (`!ip r l d s u a bs ctx ra Q.
    read RIP u = word ip /\ read RSP u = word(r+24) /\
    bytes_loaded u (word ip) ht_scale_relay_mc /\
    read (memory :> bytes64 (word (r+24))) u = ra /\
    read RBX u = a /\ read R12 u = word(LENGTH (bs:byte list)) /\ read R13 u = ctx /\
    ht_scale_fixed r l d s u /\
    (!v. read RIP v = ra /\ read RSP v = word_add (word(r+24)) (word 8) /\
         read RAX v = word 0 ==> Q v) /\
    (~(read RAX u = word 0) ==>
       !v. ht_scale_fixed r l d s v /\ ht_scale_next ip r a bs ctx (read RAX u) v ==>
           eventually x86 Q v)
    ==> eventually x86 Q u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `read RAX u = word 0` THENL
   [MP_TAC (SPEC `u:x86state` (REWRITE_RULE[ensures]
      (SPECL [`ip:num`;`ra:int64`;`word(r+24):int64`] HT_SCALE_STOP))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ht_scale_then THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_MESON_TAC[];
    SUBGOAL_THEN `~(val(read RAX u) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0];ALL_TAC] THEN
    MP_TAC (SPEC `u:x86state` (REWRITE_RULE[ensures]
     (MATCH_MP (SPECL [`ip:num`;`a:int64`;`word(LENGTH(bs:byte list)):int64`;`ctx:int64`;
         `read RAX u`;`word(r+24):int64`;`read memory u`] HT_SCALE_JUMP)
        (ASSUME `~(val(read RAX u) = 0)`)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ht_scale_then THEN
    X_GEN_TAC `v:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `v:x86state` o C MATCH_MP
      (ASSUME `~(read RAX u = word 0)`)) THEN
    ASM_REWRITE_TAC[ht_scale_next] THEN
    UNDISCH_TAC `ht_scale_fixed r l d s u` THEN ASM_REWRITE_TAC[ht_scale_fixed]]);;

let HT_SCALE_BRIDGE = prove
 (`!pc ip r l d t f n gs bs a ctx ra ptr ws axs vr vectors s Q.
    ht_scale_entry pc ip r l d t f n gs bs a ctx ra ptr ws axs vr vectors s /\
    (!v. read RIP v = ra /\ read RSP v = word_add (word(r+24)) (word 8) /\
         read RAX v = word 0 ==> Q v) /\
    (!v count src qs g plan. ht_scale_fixed r l d s v /\
         ht_scale_next ip r a bs ctx count v /\
         ht_scale_ready gs ws axs vectors count src qs g plan ==>
         eventually x86 Q v)
    ==> eventually x86 Q s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_scale_entry] THEN STRIP_TAC THEN
  SUBGOAL_THEN `r+24 < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [rq_native_entry]) THEN
    REWRITE_TAC[rq_layout] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC (SPEC `s:x86state` (REWRITE_RULE[ensures] (SPECL
    [`pc:num`;`r:num`;`l:num`;`d:num`;`t:num`;`f:num`;`n:num`;`gs:byte list`;
     `ht_scale_files (read memory s) ptr ws axs vectors`] HT_SCALE_FRONT))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ht_scale_then THEN
  X_GEN_TAC `u:x86state` THEN BETA_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    ASSUME_TAC(MATCH_MP HT_SCALE_STABLE (CONJ (ASSUME `r+24 < 2 EXP 64`) th)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[rq_restored;rq_saved_regs;PAIR_EQ] th))) THEN
  MATCH_MP_TAC (SPECL [`ip:num`;`r:num`;`l:num`;`d:num`;`s:x86state`;`u:x86state`;
    `a:int64`;`bs:byte list`;`ctx:int64`;`ra:int64`;`Q:x86state->bool`] HT_SCALE_AFTER) THEN
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `ht_scale_fixed r l d s u`) o
    SPEC `u:x86state`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `v:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o check (is_disj o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?src qs g plan. ht_scale_ready gs ws axs vectors (read RAX u) src qs g plan`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SCALE_READY THEN MAP_EVERY EXISTS_TAC
      [`ctx:int64`;`ptr:int64`;`vr:int64`;`s:x86state`;`k:num`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM (MATCH_MP_TAC o SPECL
       [`v:x86state`;`read RAX u`;`src:ht_entry list`;`qs:term list`;`g:term`;`plan:ht_entry list`]) THEN
    ASM_REWRITE_TAC[]]);;
