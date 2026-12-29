(* The work list contains only term and type tasks. In either case
   finding x in a task must imply the caller's proposition. *)
needs "../../proof/mention_code.ml";;

let ht_mn_allow = new_recursive_definition ht_seal_job_RECURSION
 `(ht_mn_allow x prop (HInspect tm) <=> MEM x (ht_tmvars tm) ==> prop) /\
  (ht_mn_allow x prop (HCover ty) <=> MEM x (ht_tyvars ty) ==> prop) /\
  (ht_mn_allow x prop (HGather ty) <=> F) /\
  (ht_mn_allow x prop (HScope v) <=> F)`;;

let ht_mn_task = new_definition
 `ht_mn_task types nodes x prop k i j <=>
    ht_seal_ref types nodes k i j /\ ht_mn_allow x prop j`;;

let HT_MN_TAG = prove
 (`!w:int64. ival w < &0 <=> 2 <= val(word_ushr w 62)`,
  REWRITE_TAC[GSYM MSB_IVAL;MSB_VAL;DIMINDEX_64;VAL_WORD_USHR] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* Retain the job represented by each key. The assembly only needs
   the two IDs. Their abstract jobs justify the recursive calls. *)
let ht_mn_key = new_definition
 `ht_mn_key types nodes x prop k w j <=>
    if ival w < &0 then
      ?l r. ht_mn_task types nodes x prop k (ht_hi31 w) l /\
            ht_mn_task types nodes x prop k (ht_lo31 w) r /\
            ht_job_work l + ht_job_work r < ht_job_work j
    else k = word 0 ==>
      ?r. ht_mn_task types nodes x prop (word 1) (ht_lo31 w) r /\
          ht_job_work r < ht_job_work j`;;

let HT_MN_TERM = prove
 (`!names types nodes x prop w tm.
    ht_key names types nodes w tm /\ (MEM x (ht_tmvars tm) ==> prop)
    ==> ht_mn_key types nodes x prop (word 0) w (HInspect tm)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `tm:term` (cases "term")) THEN
  REWRITE_TAC[ht_tmvars;MEM_APPEND] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_shape] o MATCH_MP HT_KEY_FIELDS) THEN
  ASM_REWRITE_TAC[ht_mn_key;HT_MN_TAG;ARITH;ht_mn_task] THENL
   [EXISTS_TAC `HCover a1`;EXISTS_TAC `HCover a`;EXISTS_TAC `HCover a`;
    MAP_EVERY EXISTS_TAC [`HInspect a0`;`HInspect a1`];
    MAP_EVERY EXISTS_TAC [`HInspect (Var a0 a1)`;`HInspect a2`]] THEN
  ASM_REWRITE_TAC[ht_seal_ref;ht_mn_allow;ht_tmvars;ht_job_work;ht_term_work] THEN
  REPEAT CONJ_TAC THEN TRY ARITH_TAC THEN ASM_MESON_TAC[]);;

let HT_MN_TYPE = prove
 (`!names types nodes x prop w ty.
    ht_tykey names types w ty /\ (MEM x (ht_tyvars ty) ==> prop)
    ==> ht_mn_key types nodes x prop (word 1) w (HCover ty)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `ty:type` (cases "type")) THEN
  REWRITE_TAC[ht_tyvars;MEM_APPEND] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tyshape] o MATCH_MP HT_TM_TYFIELDS) THEN
  ASM_REWRITE_TAC[ht_mn_key;HT_MN_TAG;ARITH;ht_mn_task;GSYM VAL_EQ_0;VAL_WORD_1;ARITH] THEN
  MAP_EVERY EXISTS_TAC [`HCover a0`;`HCover a1`] THEN
  ASM_REWRITE_TAC[ht_seal_ref;ht_mn_allow;ht_job_work;ht_type_work] THEN
  REPEAT CONJ_TAC THEN TRY ARITH_TAC THEN ASM_MESON_TAC[]);;

let HT_MN_KEY = prove
 (`!nb tb mb names types nodes x prop q k i j s.
    ht_goal_graph nb tb mb names types nodes s /\ types (val q) (Tyvar x) /\
    ht_mn_task types nodes x prop k i j ==>
    (~(k = word 0) /\ i = q ==> prop) /\ val k < 2 EXP 32 /\
    ht_mn_key types nodes x prop k
      (read (memory :> bytes64 (ht_key_addr (if k = word 0 then mb else tb) i)) s) j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_mn_task] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_KEYS) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SEAL_CODES) THEN
  UNDISCH_TAC `ht_seal_ref types nodes k i j` THEN UNDISCH_TAC `ht_mn_allow x prop j` THEN
  STRUCT_CASES_TAC (ISPEC `j:ht_seal_job` (cases "ht_seal_job")) THEN
  REWRITE_TAC[ht_seal_ref;ht_mn_allow] THEN DISCH_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD_0;VAL_WORD_1;ARITH;GSYM VAL_EQ_0] THENL
   [MATCH_MP_TAC HT_MN_TERM THEN EXISTS_TAC `names:num->string->bool` THEN
    ASM_SIMP_TAC[];
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      SUBGOAL_THEN `a:type = Tyvar x` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[ht_codes];ASM_MESON_TAC[ht_tyvars;MEM]];
      MATCH_MP_TAC HT_MN_TYPE THEN EXISTS_TAC `names:num->string->bool` THEN
      ASM_SIMP_TAC[]]]);;

let ht_mn_site = new_definition
 `ht_mn_site pc stack nb tb mb names types nodes s <=>
    nonoverlapping (word pc,153) (ht_visit_area stack,49152) /\
    !t. ht_protected [(ht_visit_area stack,49152)] s t ==>
       bytes_loaded t (word pc) ht_mention_mc /\ ht_goal_graph nb tb mb names types nodes t`;;

let ht_mn_state = new_definition
 `ht_mn_state pc stack nb tb mb names types nodes x prop q todo s <=>
    ht_mn_site pc stack nb tb mb names types nodes s /\
    types (val q) (Tyvar x) /\ ALL (ht_mn_allow x prop) todo /\
    read RSP s = stack /\ read RDI s = tb /\ read RSI s = mb /\ read RDX s = q /\
    read R15 s = ht_visit_area stack /\ read R14 s = word(LENGTH todo) /\
    LENGTH todo <= 3072 /\ ht_seal_store types nodes (read memory s) (ht_visit_area stack) todo`;;

let HT_MN_READ = prove
 (`!pc stack nb tb mb names types nodes s.
    ht_mn_site pc stack nb tb mb names types nodes s ==>
      bytes_loaded s (word pc) ht_mention_mc /\ ht_goal_graph nb tb mb names types nodes s`,
  REWRITE_TAC[ht_mn_site;ht_protected] THEN MESON_TAC[]);;

let HT_MN_ADVANCE = prove
 (`!pc stack nb tb mb names types nodes s t.
    ht_mn_site pc stack nb tb mb names types nodes s /\ ht_poly_keep stack s t ==>
    ht_mn_site pc stack nb tb mb names types nodes t`,
  REWRITE_TAC[ht_mn_site;ht_poly_keep] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN ASM_MESON_TAC[]);;

let HT_MN_FETCHED = prove
 (`!pc stack nb tb mb names types nodes x prop q todo s t.
    ht_mn_state pc stack nb tb mb names types nodes x prop q todo s /\ ht_mn_read s t
    ==> ht_mn_state pc stack nb tb mb names types nodes x prop q todo t /\ ht_poly_keep stack s t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_mn_state] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_MN_READ_KEEP) THEN
  SUBGOAL_THEN `ht_poly_keep stack s t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_poly_keep;ht_protected;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_MN_ADVANCE THEN EXISTS_TAC `s:x86state` THEN
  ASM_REWRITE_TAC[]);;

let HT_MN_PUSH = prove
 (`!pc stack nb tb mb names types nodes x prop q todo s t k i j.
    ht_mn_state pc stack nb tb mb names types nodes x prop q todo s /\ LENGTH todo < 3072 /\
    ht_seal_write (ht_cell (ht_visit_area stack) (LENGTH todo)) 8 R14 s t /\
    read R14 t = word(SUC(LENGTH todo)) /\
    read (memory :> bytes64 (ht_cell (ht_visit_area stack) (LENGTH todo))) t =
      ht_seal_word k i /\ val k < 2 EXP 32 /\ val i < 2 EXP 32 /\ ht_mn_task types nodes x prop k i j
    ==> ht_mn_state pc stack nb tb mb names types nodes x prop q (CONS j todo) t /\
        ht_poly_keep stack s t /\ read RBP t = read RBP s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_mn_state;ht_mn_task] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`stack:int64`;`LENGTH(todo:ht_seal_job list)`;`s:x86state`;`t:x86state`]
    HT_SEAL_PUSH_KEEP) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(ASSUME `ht_poly_keep stack s t`) THEN REWRITE_TAC[ht_poly_keep] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ALL;LENGTH] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_MN_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    ASM_ARITH_TAC;
    MATCH_MP_TAC HT_SEAL_PUSH THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`k:int64`;`i:int64`] THEN
    ASM_REWRITE_TAC[]]);;

let ht_mn_post = new_definition
 `ht_mn_post pc prop t <=>
    read RIP t = word(pc+144) \/ read RIP t = word(pc+147) /\ prop`;;

let ht_mn_visit = new_definition
 `ht_mn_visit pc stack nb tb mb names types nodes x prop q fuel bound <=>
    !todo k i j. ht_mn_task types nodes x prop k i j ==>
    ensures x86
     (\s. ht_mn_state pc stack nb tb mb names types nodes x prop q todo s /\
          ht_jobs_work (CONS j todo) <= bound /\ read RBP s = fuel /\ ht_mn_next pc k i s)
     (ht_mn_post pc prop) (ht_poly_keep stack)`;;

let ht_mn_params = ht_seal_params @ [`x:string`;`prop:bool`;`q:int64`];;

let ht_mn_facts todo st =
  let h = REWRITE_RULE[ht_mn_state] (ASSUME
   (list_mk_comb(`ht_mn_state`,ht_mn_params @ [todo;st]))) in
  let site = CONJUNCT1 h in
  STRIP_ASSUME_TAC h THEN STRIP_ASSUME_TAC (MATCH_MP HT_MN_READ site) THEN
  ASSUME_TAC (CONJUNCT1(REWRITE_RULE[ht_mn_site] site));;

let ht_mn_start_tac todo =
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_mn_facts todo `s:x86state`;;

let ht_mn_lift =
  X_GEN_TAC `z:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_POLY_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];;
