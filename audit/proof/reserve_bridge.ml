(* The VM returns to the arena builder, which falls through to the
   original relay. The relay preserves the entire memory on transfer. *)
needs "../../proof/reserve_store.ml";;

let HT_RESERVE_RELAY = prove
 (`!ip r u a bs ctx ra Q.
    read RIP u = word ip /\ read RSP u = word(r+24) /\
    bytes_loaded u (word ip) ht_scale_relay_mc /\
    read (memory :> bytes64 (word (r+24))) u = ra /\
    read RBX u = a /\ read R12 u = word(LENGTH (bs:byte list)) /\ read R13 u = ctx /\
    (!v. read RIP v = ra /\ read RSP v = word_add (word(r+24)) (word 8) /\
         read RAX v = word 0 ==> Q v) /\
    (~(read RAX u = word 0) ==>
       !v. read memory v = read memory u /\ ht_scale_next ip r a bs ctx (read RAX u) v ==>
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
    ASM_REWRITE_TAC[ht_scale_next]]);;

let ht_reserve_site = new_definition
 `ht_reserve_site ip r l d s a bs ctx cfg ra ptr ws root pins axs vr vectors <=>
    nonoverlapping (ctx,512) (word ip,920) /\ nonoverlapping (ctx,512) (cfg,96) /\
    (!u. ht_scale_fixed r l d s u ==>
       bytes_loaded u (word ip) ht_reserve_mc /\
       ht_reserve_args cfg ptr ws root pins axs vr vectors u) /\
    (!u v. ht_scale_fixed r l d s u /\ ht_protected [(ctx,512)] u v ==>
       bytes_loaded v (word(ip+920)) ht_scale_relay_mc /\
       read (memory :> bytes64 (word(r+24))) v = ra /\
       ht_reserve_empty ((ip+920)+579) (word(r+24)) ra a bs ctx ptr ws root pins axs vr vectors v /\
       ht_scale_files (read memory v) ptr ws axs vectors =
       ht_scale_files (read memory s) ptr ws axs vectors)`;;

let HT_RESERVE_RUN = prove
 (`!ip r l d s a bs ctx cfg ra ptr ws root pins axs vr vectors u Q.
    ht_reserve_site ip r l d s a bs ctx cfg ra ptr ws root pins axs vr vectors /\
    ht_scale_fixed r l d s u /\
    read RIP u = word ip /\ read RSP u = word(r+24) /\ read RBP u = cfg /\
    read RBX u = a /\ read R12 u = word(LENGTH (bs:byte list)) /\ read R13 u = ctx /\
    (!w. read RIP w = ra /\ read RSP w = word_add (word(r+24)) (word 8) /\
         read RAX w = word 0 ==> Q w) /\
    (~(read RAX u = word 0) ==>
       !w. ht_scale_next (ip+920) r a bs ctx (read RAX u) w /\
           ht_reserve_store ((ip+920)+579) (word(r+24)) ra a bs ctx
             (ht_reserve_cap (word(LENGTH bs))) ptr ws root pins axs vr vectors w /\
           ht_sg_goal ctx ptr ws w /\ ht_xa_views ctx axs w /\ ht_td_vectors vr vectors w /\
           ht_scale_files (read memory w) ptr ws axs vectors =
           ht_scale_files (read memory s) ptr ws axs vectors
           ==> eventually x86 Q w)
    ==> eventually x86 Q u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_reserve_site] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `ht_scale_fixed r l d s u`) o
    SPEC `u:x86state`) THEN
  MP_TAC (SPECL [`ip:num`;`ctx:int64`;`cfg:int64`;`word(LENGTH(bs:byte list)):int64`;
    `ptr:int64`;`ws:int16 list`;`root:int64`;`pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`;
    `axs:num->int64#int16 list`;`vr:int64`;`vectors:(int64#int16 list)list`]
    (REWRITE_RULE[ensures] (INST_TYPE [`:(int64#byte list)#(int64#int16 list)#int64#int16 list`,`:A`] HT_RESERVE_SETUP))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (MP_TAC o SPEC `u:x86state`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ht_scale_then THEN
  X_GEN_TAC `v:x86state` THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (STRIP_ASSUME_TAC o MATCH_MP HT_RESERVE_FRAME)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o C MATCH_MP
    (CONJ (ASSUME `ht_scale_fixed r l d s u`) (ASSUME `ht_protected [(ctx,512)] u v`)) o
    SPECL [`u:x86state`;`v:x86state`]) THEN
  MATCH_MP_TAC (SPECL [`ip+920`;`r:num`;`v:x86state`;`a:int64`;`bs:byte list`;`ctx:int64`;
                       `ra:int64`;`Q:x86state->bool`] HT_RESERVE_RELAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `w:x86state` THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `w:x86state` o C MATCH_MP
    (ASSUME `~(read RAX u = word 0)`)) THEN
  SUBGOAL_THEN `ht_protected [(ctx,512)] u w` ASSUME_TAC THENL
   [UNDISCH_TAC `ht_protected [(ctx,512)] u v` THEN
    ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  FIRST_ASSUM (fun fields ->
    let copied = MATCH_MP HT_RESERVE_SAME (CONJ (ASSUME `read memory w = read memory v`) fields) in
    FIRST_ASSUM (fun post ->
      let kept = MATCH_MP (SPECL [`u:x86state`;`w:x86state`] post)
        (CONJ (ASSUME `ht_scale_fixed r l d s u`) (ASSUME `ht_protected [(ctx,512)] u w`)) in
      STRIP_ASSUME_TAC(MATCH_MP HT_RESERVE_STORE (CONJ (el 2 (CONJUNCTS kept)) copied)))) THEN
  ASM_REWRITE_TAC[]);;
