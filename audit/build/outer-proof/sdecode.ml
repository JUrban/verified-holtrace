(* A filter hit leaves just three possible source constructors.
   The target shape is checked separately, including the binder type. *)
needs "../outer-proof/sframe.ml";;

let HT_SM_FIELDS = prove
 (`!named types nodes x t. ht_lkey named types nodes x t ==>
    ht_lshape named types nodes t (val(word_ushr x 62)) (val(ht_hi31 x)) (val(ht_lo31 x))`,
  REWRITE_TAC[ht_lkey] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `tag:num` (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))))) THEN
  SUBGOAL_THEN `tag < 2 EXP 64 /\ a < 2 EXP 64 /\ b < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_SIMP_TAC[HT_UNPACK;VAL_WORD;DIMINDEX_64;MOD_LT]]);;

let HT_SM_HIT = prove
 (`!named types nodes t k i j h m.
    ht_lshape named types nodes t (val (k:int64)) i j /\
    ~(word_and (ht_proj_mask h t) m = word 0) ==>
    (k = word 0 /\ (?v. t = HLeaf(HFree v))) \/ k = word 2 \/ k = word 3`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `t:ht_local` (cases "ht_local")) THEN
  REWRITE_TAC[ht_lshape;ht_proj_mask;WORD_AND_0;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN TRY (REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  STRUCT_CASES_TAC (ISPEC `a:ht_local_ref` (cases "ht_local_ref")) THEN
  REWRITE_TAC[ht_ref_mask;WORD_AND_0;VAL_WORD_0] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let HT_SM_APP = prove
 (`!named types nodes t i j.
    ht_lshape named types nodes t 2 i j ==>
    ?l r. t = HApp l r /\ nodes i l /\ nodes j r`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `t:ht_local` (cases "ht_local")) THEN
  REWRITE_TAC[ht_lshape] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let HT_SM_LAM = prove
 (`!named types nodes t i j.
    ht_lshape named types nodes t 3 i j ==>
    ?ty r. t = HLam ty r /\ types i ty /\ nodes j r`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `t:ht_local` (cases "ht_local")) THEN
  REWRITE_TAC[ht_lshape] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let ht_sm_case = new_definition
 `ht_sm_case pc nodes il l r d s <=>
    read RIP s = word(pc+245) \/
    read RIP s = word(pc+209) /\
      nodes (val(read R9 s)) (ht_lreplace (ht_simage il) l) /\ nodes (val(read R10 s)) r \/
    read RIP s = word(pc+180) /\ (?v. l = HLeaf(HFree v)) /\
      nodes (val(read R9 s)) l /\ nodes (val(read R10 s)) r \/
    read RIP s = word(pc+16) /\
      (?ty u v. l = HLam ty u /\ r = HLam ty v /\
          nodes (val(read R9 s)) u /\ nodes (val(read R10 s)) v) \/
    read RIP s = word(pc+144) /\ d < 393216 /\
      read R11 s = read R9 s /\ read RAX s = read R10 s /\
      (?u v m n. l = HApp u v /\ r = HApp m n /\
         nodes (val(ht_hi31(read R9 s))) u /\ nodes (val(ht_lo31(read R9 s))) v /\
         nodes (val(ht_hi31(read R10 s))) m /\ nodes (val(ht_lo31(read R10 s))) n)`;;

let ht_sm_decode_spec =
 `!pc nodes named types il a b l r x y d fuel s.
    ht_codes types /\ nodes (val a) l /\ nodes (val b) r /\
    ht_lkey named types nodes x l /\ ht_lkey named types nodes y r /\ d <= 393216 /\
    (if fuel:int64 = word 0 then read RIP s = word(pc+245)
          else if word_and (ht_proj_mask (ht_named_id named) l) (ht_smask (ht_named_id named) il) = word 0 then
            read RIP s = word(pc+209) /\ read R9 s = a /\ read R10 s = b
          else if word_ushr x 62 = word 0 then
            read RIP s = word(pc+180) /\ read R9 s = a /\ read R10 s = b
          else if ~(word_ushr y 62 = word_ushr x 62) then read RIP s = word(pc+245)
          else if word_ushr x 62 = word 2 then
              if val (word d:int64) < 393216 then read RIP s = word(pc+144) /\
                 read R9 s = x /\ read R10 s = y /\ read R11 s = x /\ read RAX s = y
              else read RIP s = word(pc+245)
          else if word_ushr y 31 = word_ushr x 31 then
                 read RIP s = word(pc+16) /\ read R9 s = ht_lo31 x /\ read R10 s = ht_lo31 y
          else read RIP s = word(pc+245))
    ==> ht_sm_case pc nodes il l r d s`;;

let HT_SM_DECODE = prove
 (ht_sm_decode_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sm_case] THEN
  DISCH_THEN(fun th ->
    let tys,na,nb,l,r,d,h = match CONJUNCTS th with
      | [a;b;c;d;e;f;g] -> a,b,c,d,e,f,g | _ -> failwith "sm" in
    MAP_EVERY ASSUME_TAC [tys;na;nb;d] THEN
    LABEL_TAC "left" (MATCH_MP HT_SM_FIELDS l) THEN
    LABEL_TAC "right" (MATCH_MP HT_SM_FIELDS r) THEN MP_TAC h) THEN
  COND_CASES_TAC THENL [MESON_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [STRIP_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP HT_REPLACE_SKIP th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "left" (fun l -> FIRST_ASSUM(fun h ->
    MP_TAC(MATCH_MP HT_SM_HIT (CONJ l h)))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~(word_ushr (x:int64) 62 = word 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[prove(`~(word 2:int64 = word 0) /\ ~(word 3:int64 = word 0)`,CONV_TAC WORD_REDUCE_CONV)];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL [DISCH_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  let fields th =
    ASSUM_LIST (fun asl -> MAP_EVERY (fun lab -> REMOVE_THEN lab (fun h -> STRIP_ASSUME_TAC
      (let h' = CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE(VAL_WORD::DIMINDEX_64::filter (is_eq o concl) asl) h) in MATCH_MP th h')))
    ["left";"right"]) in
  COND_CASES_TAC THENL
   [COND_CASES_TAC THENL [ALL_TAC;DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
    STRIP_TAC THEN REPLICATE_TAC 4 DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `d < 393216` ASSUME_TAC THENL
     [UNDISCH_TAC `val(word d:int64) < 393216` THEN
      ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;ARITH_RULE `d <= 393216 ==> d < 2 EXP 64`];
      ALL_TAC] THEN
    fields HT_SM_APP THEN ASM_REWRITE_TAC[ht_local_INJ] THEN ASM_MESON_TAC[];
    COND_CASES_TAC THENL [ALL_TAC;DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN STRIP_TAC THEN
    REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `word_ushr (x:int64) 62 = word 3` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    fields HT_SM_LAM THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_hi31;ht_codes]) THEN
    UNDISCH_THEN `word_ushr (y:int64) 31 = word_ushr x 31`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN ASM_MESON_TAC[]]);;
