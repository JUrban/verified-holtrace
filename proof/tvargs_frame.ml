(* The result array grows by one word per successful lookup. Keep its
   written prefix across calls and the remaining name rows across both
   the call and the write. *)
needs "../../proof/tvargs_code.ml";;

let ht_va_writes = new_definition
 `ht_va_writes stack arr n =
    [(word_sub stack (word 8):int64,8);(arr:int64,8*n)]`;;

let ht_va_room = new_definition
 `ht_va_room pc stack arr n <=>
    n <= 2 EXP 61 /\ ALL (nonoverlapping (word pc,156)) (ht_va_writes stack arr n) /\
    nonoverlapping (word_sub stack (word 8),8) (arr,8*n)`;;

let ht_va_frame = new_definition
 `ht_va_frame stack arr n s t <=>
    ht_claim_regs s t /\ read RBP t = read RBP s /\ ht_protected (ht_va_writes stack arr n) s t`;;

let HT_VA_TRANS = prove
 (`!stack arr n s t u. ht_va_frame stack arr n s t /\ ht_va_frame stack arr n t u ==>
    ht_va_frame stack arr n s u`,
  REWRITE_TAC[ht_va_frame;ht_claim_regs;ht_protected] THEN MESON_TAC[]);;

let HT_VA_OPEN_KEEP = prove
 (`!s t. ht_va_open s t ==> ht_claim_regs s t /\ read RBP t = read RBP s /\
    read RSP t = read RSP s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_va_open;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_VA_PUSH_KEEP = prove
 (`!stack s t. ht_va_push stack s t ==>
    ht_chn_regs s t /\ ht_protected [(word_sub stack (word 8),8)] s t`,
  REWRITE_TAC[ht_va_push;ht_chn_regs] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_VA_PUSH_FRAME = prove
 (`!stack arr n s t. ht_va_push stack s t ==> ht_va_frame stack arr n s t`,
  REWRITE_TAC[ht_va_frame;ht_claim_regs;ht_va_writes;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_chn_regs;ht_protected;ALL] o
    MATCH_MP HT_VA_PUSH_KEEP) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_VA_PUT_KEEP = prove
 (`!arr j s t. ht_va_put arr j s t ==>
    ht_claim_regs s t /\ read RBP t = read RBP s /\ read RSP t = read RSP s /\
    ht_protected [(word_add arr (word(8*j)),8)] s t`,
  REWRITE_TAC[ht_va_put;ht_claim_regs] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_VA_PUT_FRAME = prove
 (`!stack arr n s t j. j < n /\ ht_va_put arr j s t ==> ht_va_frame stack arr n s t`,
  REWRITE_TAC[ht_va_frame;ht_claim_regs;ht_va_writes;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs;ht_protected;ALL] o MATCH_MP HT_VA_PUT_KEEP)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC);;

let HT_VA_EXIT_KEEP = prove
 (`!s t. ht_va_exit s t ==>
    ht_chn_regs s t /\ read memory t = read memory s`,
  REWRITE_TAC[ht_va_exit;ht_chn_regs] THEN HT_READ_FRAME_TAC);;

let HT_VA_STATIC = prove
 (`!stack arr n s t. ht_chn_regs s t /\ read memory t = read memory s ==> ht_va_frame stack arr n s t`,
  REWRITE_TAC[ht_va_frame;ht_chn_regs;ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_VA_APPEND = prove
 (`!pc stack arr n acc s t u v i.
    ht_va_room pc stack arr n /\ LENGTH acc < n /\ ht_arena arr acc s /\
    ht_va_push stack s t /\ read memory u = read memory t /\ ht_va_put arr (LENGTH acc) u v /\
    read (memory :> bytes64 (word_add arr (word(8*LENGTH acc)))) v = i
    ==> ht_arena arr (CONS i acc) v`,
  REWRITE_TAC[ht_va_room;ht_va_writes;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_VA_PUSH_KEEP) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_VA_PUT_KEEP) THEN
  SUBGOAL_THEN `ht_arena arr acc u` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_arena;READ_COMPONENT_COMPOSE] THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
       GSYM ht_arena] THEN
    MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
      [`[(arr:int64,8*LENGTH(acc:int64 list))]`;`[(word_sub stack (word 8):int64,8)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_ARENA_FOOTPRINT;ALLPAIRS;ALL] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[HT_ARENA_CONS] THEN MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
    [`[(arr:int64,8*LENGTH(acc:int64 list))]`;`[(word_add arr (word(8*LENGTH(acc:int64 list))):int64,8)]`;
     `u:x86state`] THEN
  ASM_REWRITE_TAC[HT_ARENA_FOOTPRINT;ALLPAIRS;ALL] THEN NONOVERLAPPING_TAC);;

let ht_va_site = new_definition
 `ht_va_site pc stack ra arr n ctx nb tb names types ks s <=>
    !t. ht_protected (ht_va_writes stack arr n) s t ==>
      bytes_loaded t (word pc) ht_tvargs_mc /\
      read (memory :> bytes64 stack) t = ra /\
      read (memory :> bytes64 ctx) t = nb /\
      read (memory :> bytes64 (word_add ctx (word 32))) t = tb /\
      read (memory :> bytes64 (word_add ctx (word 40))) t = word(LENGTH ks) /\
      ht_tf_keys nb tb names types ks t`;;

let ht_va_source = new_definition
 `ht_va_source stack arr n vs row s <=>
    nonoverlapping (row,16*LENGTH(vs:string list)) (word_sub stack (word 8),8) /\
    !t. ht_protected (ht_va_writes stack arr n) s t ==> ht_ord_data vs row t`;;

let HT_VA_READ = prove
 (`!pc stack ra arr n ctx nb tb names types ks s.
    ht_va_site pc stack ra arr n ctx nb tb names types ks s ==>
      bytes_loaded s (word pc) ht_tvargs_mc /\ read (memory :> bytes64 stack) s = ra /\
      read (memory :> bytes64 ctx) s = nb /\
      read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
      read (memory :> bytes64 (word_add ctx (word 40))) s = word(LENGTH ks) /\
      ht_tf_keys nb tb names types ks s`,
  REWRITE_TAC[ht_va_site] THEN REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
  REWRITE_TAC[ht_protected]);;

let HT_VA_SITE = prove
 (`!pc stack ra arr n ctx nb tb names types ks s t.
    ht_va_site pc stack ra arr n ctx nb tb names types ks s /\ ht_va_frame stack arr n s t ==>
    ht_va_site pc stack ra arr n ctx nb tb names types ks t`,
  REWRITE_TAC[ht_va_site;ht_va_frame] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN ASM_MESON_TAC[]);;

let HT_VA_ROWS = prove
 (`!stack arr n vs row a xs s.
    ht_ds_rows a xs vs row s /\ LENGTH xs < 2 EXP 64 /\
    ALLPAIRS nonoverlapping [(a,LENGTH xs);(row,16*LENGTH vs)] (ht_va_writes stack arr n)
    ==> ht_va_source stack arr n vs row s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_va_source] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_va_writes;ALLPAIRS;ALL]) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN MATCH_MP_TAC HT_ORD_ROWS THEN
  MAP_EVERY EXISTS_TAC [`a:int64`;`xs:byte list`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
    [`[(a:int64,LENGTH(xs:byte list));(row:int64,16*LENGTH(vs:string list))]`;
     `ht_va_writes stack arr n`;`s:x86state`] THEN ASM_REWRITE_TAC[HT_DS_ROWS_FOOTPRINT]);;

let HT_VA_HEAD = prove
 (`!stack arr n v vs row s t.
    ht_va_source stack arr n (CONS v vs) row s /\ ht_va_frame stack arr n s t ==>
    nonoverlapping (row,16) (word_sub stack (word 8),8) /\
    ?a bs. read (memory :> bytes64 row) t = a /\
           read (memory :> bytes64 (word_add row (word 8))) t = word(LENGTH bs) /\
           ht_input t a bs /\ LENGTH bs < 2 EXP 64 /\ MAP val bs = ht_text v`,
  REWRITE_TAC[ht_va_source;ht_va_frame;LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [NONOVERLAPPING_TAC;FIRST_X_ASSUM (MP_TAC o SPEC `t:x86state`) THEN
    ASM_REWRITE_TAC[ht_ord_data] THEN MESON_TAC[]]);;

let HT_VA_TAIL = prove
 (`!stack arr n v vs row s t.
    ht_va_source stack arr n (CONS v vs) row s /\ ht_va_frame stack arr n s t ==>
    ht_va_source stack arr n vs (word_add row (word 16)) t`,
  REWRITE_TAC[ht_va_source;ht_va_frame;LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `u:x86state`) THEN
  ANTS_TAC THENL [RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN
    ASM_MESON_TAC[];REWRITE_TAC[ht_ord_data] THEN MESON_TAC[]]);;
