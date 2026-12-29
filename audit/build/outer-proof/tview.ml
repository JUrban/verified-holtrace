(* The caller supplies live, disjoint stores and valid absolute slot
   references. It does not choose projections, scan roots or ranges. *)
needs "../outer-proof/tstore.ml";;

let ht_ta_safe = new_definition
 `ht_ta_safe pc stack ctx slots cache wire base masks nodes named types p il tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s <=>
    16*LENGTH il <= 2 EXP 64 /\
    nonoverlapping (word(pc+182),69) (p,16*LENGTH il) /\
    nonoverlapping (word(pc+329),813) (ht_sc_area stack 3145808) /\
    nonoverlapping (p,16*LENGTH il) (ht_sc_area stack 3145808) /\
    nonoverlapping (stack,8) (p,16*LENGTH il) /\
    (!t. ht_protected (ht_tr_area stack p il) s t ==>
       ht_ta_live pc ctx slots cache wire base masks nodes named types p tms cells ends i n
          used db ws nb tb names ts ks cap tbl tys tslots tws t /\
       (!j. j <= SUC n ==> ht_boundary ends j t = ht_boundary ends j s))`;;

let ht_ta_safe_tm =
 `ht_ta_safe pc stack ctx slots cache wire base masks nodes named types p il tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s`;;

let HT_TA_FIRST = prove
 (`!pc stack ctx slots cache wire base masks nodes named types p il tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s.
    ht_ta_safe pc stack ctx slots cache wire base masks nodes named types p il tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s ==>
    ht_ta_live pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s`,
  REWRITE_TAC[ht_ta_safe;ht_protected] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `s:x86state` th)) THEN SIMP_TAC[]);;

let ht_ta_select_spec =
 `!pc stack ctx slots cache wire base masks nodes named types p il tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s f g j h q.
    ht_ta_safe pc stack ctx slots cache wire base masks nodes named types p il tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s /\
    ht_encoded named cache (read memory s) f g /\ ht_sl_codes named nodes f /\
    j <= n /\ ht_slot db j (h,q) ==>
    ht_cv_list (ht_sa_roots (ht_protected (ht_tr_area stack p il) s) slots cache nodes)
      (ht_cell cells (ht_sa_start ends j s)) (ht_cell cells (ht_sa_end ends j s)) (ht_local_list h) /\
    ht_sa_roots (ht_protected (ht_tr_area stack p il) s) slots cache nodes
      (ht_cell cells (ht_sa_end ends j s)) (ht_localize q []) /\
    ht_range cells ends slots cache tb types named (read memory s) f g j h q
      (ht_sa_start ends j s) (ht_sa_end ends j s) /\
    (ht_flat_type tb slots (ht_cell cells (ht_sa_end ends j s)) (read memory s) = word 0
       ==> ht_wt q /\ typeof q = Bool)`;;

let HT_TA_SELECT = prove
 (ht_ta_select_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ta_safe] THEN STRIP_TAC THEN
  let protect = `ht_protected (ht_tr_area stack p il) s` in
  SUBGOAL_THEN `ht_protected (ht_tr_area stack p il) s s` ASSUME_TAC THENL
   [REWRITE_TAC[ht_protected];ALL_TAC] THEN
  MP_TAC(SPECL [`cells:int64`;`ends:int64`;`used:num`;`tms:term list`;`db:(term list#term)list`;
     `slots:int64`;`types:num->type->bool`;`named:num->term->bool`;`ws:int64 list`;`nb:int64`;
     `tb:int64`;`wire:int64`;`names:num->string->bool`;`cache:int64`;`f:ht_local->int64`;
     `g:int64->ht_local`;`nodes:num->ht_local->bool`;protect;`j:num`;`h:term list`;`q:term`;
     `ht_sa_start ends j s`;`ht_sa_end ends j s`] HT_SA_CHOOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC(MATCH_MP (SPEC `t:x86state` th)
      (ASSUME `ht_protected (ht_tr_area stack p il) s t`))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(SPECL (ht_ta_live_args @ [`t:x86state`;`read memory s`;`f:ht_local->int64`;
       `g:int64->ht_local`]) HT_TA_STORE) THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `j <= SUC n /\ SUC j <= SUC n` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC;FIRST_ASSUM(fun th -> REWRITE_TAC[ht_sa_start;ht_sa_end;
          MATCH_MP (SPEC `j:num` th) (ASSUME `j <= SUC n`);
          MATCH_MP (SPEC `SUC j` th) (ASSUME `SUC j <= SUC n`)])]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (fun th -> STRIP_ASSUME_TAC(MATCH_MP (SPEC `s:x86state` th)
         (ASSUME `ht_protected (ht_tr_area stack p il) s s`))))) THEN ASM_REWRITE_TAC[]]);;

let ht_ta_site_spec =
 `!pc stack ctx slots cache wire base masks nodes named types p il tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s u v x y.
    ht_ta_safe pc stack ctx slots cache wire base masks nodes named types p il tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s /\
    i < n /\ ht_boundary ends i s = word u /\ ht_boundary ends (SUC i) s = word(v+1) /\
    ht_boundary ends n s = word x /\ ht_boundary ends (SUC n) s = word(y+1) ==>
    ht_tr_site pc stack ctx slots cache wire base tb nodes named types names p il
       (ht_sa_roots (ht_protected (ht_tr_area stack p il) s) slots cache nodes)
        tys tslots cells ends i n u v x y s`;;

let HT_TA_SITE = prove
 (ht_ta_site_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let safe = ASSUME ht_ta_safe_tm in
  STRIP_ASSUME_TAC(MATCH_MP HT_TA_DATA (MATCH_MP HT_TA_FIRST safe)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_ta_safe] safe) THEN
  ASM_REWRITE_TAC[ht_tr_site] THEN X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let live,bnds = CONJ_PAIR(MATCH_MP (SPEC `t:x86state` th)
      (ASSUME `ht_protected (ht_tr_area stack p il) s t`)) in
    STRIP_ASSUME_TAC(MATCH_MP HT_TA_DATA live) THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_ta_live] live) THEN
    LABEL_TAC "bnds" bnds) THEN
  ASM_REWRITE_TAC[ht_tr_fields] THEN
  SUBGOAL_THEN `ht_boundary ends i t = word u /\ ht_boundary ends (SUC i) t = word(v+1) /\
      ht_boundary ends n t = word x /\ ht_boundary ends (SUC n) t = word(y+1)` MP_TAC THENL
   [USE_THEN "bnds" (fun th -> MAP_EVERY (fun j -> MP_TAC(SPEC j th) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_TAC]) [`i:num`;`SUC i`;`n:num`;`SUC n`]) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_boundary;ht_cell] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC HT_TA_TABLE THEN
  MAP_EVERY EXISTS_TAC [`masks:int64`;`word_add ctx (word 216):int64`;`cap:num`;`tbl:int64`;`ks:int64 list`;`nb:int64`] THEN
  ASM_REWRITE_TAC[ht_sa_roots] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `t:x86state`) THEN ASM_REWRITE_TAC[]);;
