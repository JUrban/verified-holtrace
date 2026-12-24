(* The ordinary interner only sees the keys that need physical buckets.
   Fresh plain projections can be written directly into the dense store. *)
needs "../../proof/lintern.ml";;
needs "../../proof/project_filter.ml";;

let ht_mhash = new_definition
 `ht_mhash cap named types nodes =
    ht_direct_hash (ht_near cap) (2 EXP 28) (ht_direct_key named) named types nodes`;;

let ht_mmasks = new_definition
 `ht_mmasks named nodes n masks s <=>
    !i. i <= n ==> !x. nodes i x ==>
       read (memory :> bytes32 (word_add masks (word(4*i)))) s =
       ht_proj_mask (ht_named_id named) x`;;

let ht_mstore = new_definition
 `ht_mstore named types nodes ks p cap base tbl masks s <=>
    ht_graph (ht_lkey named types) nodes ks /\
    read (memory :> bytes64 p) s = base /\
    read (memory :> bytes64 (word_add p (word 8))) s = word(LENGTH ks) /\
    read (memory :> bytes64 (word_add p (word 16))) s = word cap /\
    read (memory :> bytes64 (word_add p (word 24))) s = tbl /\
    read (memory :> bytes64 (word_add p (word 32))) s = masks /\
    ht_dictionary (ht_mhash cap named types nodes) cap base tbl (2 EXP 28) ks s /\
    ht_mmasks named nodes (LENGTH ks) masks s`;;

let ht_moutput = new_definition
 `ht_moutput named types nodes t p cap base tbl masks s <=>
    read RAX s = word 0 \/
    ?ns ks. ht_mstore named types ns ks p cap base tbl masks s /\
            ns (val(read RAX s)) t /\ (!j u. nodes j u ==> ns j u) /\
            (!j u. ns j u /\ ht_plain_local u ==> u = t \/ ?i. nodes i u)`;;

let ht_mintern_spec =
 `!named types nodes ks p cap base tbl masks t k flag pc stack ra.
    ht_codes named /\ ht_codes types /\
    ht_graph (ht_lkey named types) nodes ks /\ ~ht_direct_key named t /\
    ht_lkey named types nodes k t /\
    word_zx (flag:int64) = ht_proj_mask (ht_named_id named) t /\
    cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(p,40);(masks,4*(cap+1))]
                            [(base,16*cap);(tbl,8*(2 EXP 28))] /\
    nonoverlapping (p,40) (masks,4*(cap+1)) /\
    nonoverlapping (word pc,LENGTH ht_lintern_mc) (word_sub stack (word 16),16) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_lintern_mc);(word_sub stack (word 16),24)]
                 [(p,40);(masks,4*(cap+1));(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_lintern_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [p;k;flag] s /\
           ht_mstore named types nodes ks p cap base tbl masks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RDI s = p /\ ht_moutput named types nodes t p cap base tbl masks s)
      (MAYCHANGE [RIP;RSP;RDI;RSI;RAX;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add p (word 8))] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 16),16);
                  memory :> bytes(masks,4*(cap+1));
                  memory :> bytes(tbl,8*(2 EXP 28));memory :> bytes(base,16*cap)])`;;


let HT_MHASH_SELECT = prove
 (`!named types nodes ks cap k t.
    ht_codes named /\ ht_codes types /\ ht_graph (ht_lkey named types) nodes ks /\
    ht_lkey named types nodes k t /\ ~ht_direct_key named t
    ==> ht_near cap k = ht_mhash cap named types nodes k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_mhash] THEN
  MP_TAC (SPECL [`ht_near cap`;`2 EXP 28`;`ht_direct_key named`;
      `named:num->term->bool`;`types:num->type->bool`;`nodes:num->ht_local->bool`;
      `k:int64`;`t:ht_local`] HT_DIRECT_SELECT) THEN
  ASM_MESON_TAC[ht_graph]);;

let HT_MSTORE_GROW = prove
 (`!named types nodes ks p cap base tbl masks t k ns ws s.
    ht_codes named /\ ht_codes types /\ ht_graph (ht_lkey named types) nodes ks /\
    ht_lkey named types nodes k t /\
    ht_gstore (ht_mhash cap named types nodes) (ht_proj_mask (ht_named_id named))
              named types ns ws p cap base tbl masks s /\
    ((ns = nodes /\ ws = ks) \/
     (ns = ht_add_graph nodes (SUC (LENGTH ks)) t /\ ws = CONS k ks))
    ==> ht_mstore named types ns ws p cap base tbl masks s /\
        (!j u. nodes j u ==> ns j u) /\
        (!j u. ns j u /\ ht_plain_local u ==> u = t \/ ?i. nodes i u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_gstore;ht_gmasks] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_gstore`)) THEN
  ASM_REWRITE_TAC[ht_mstore;ht_mmasks] THENL [MESON_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC;REWRITE_TAC[ht_add_graph] THEN MESON_TAC[]] THEN
  SUBGOAL_THEN `ht_bucket (ht_mhash cap named types (ht_add_graph nodes (SUC (LENGTH ks)) t))
      (CONS k ks) = ht_bucket (ht_mhash cap named types nodes) (CONS k ks)` MP_TAC THENL
   [REWRITE_TAC[ht_mhash] THEN MATCH_MP_TAC HT_DIRECT_NEW THEN EXISTS_TAC `t:ht_local` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ht_graph];REWRITE_TAC[ht_add_graph] THEN MESON_TAC[]];
    DISCH_TAC THEN ASM_MESON_TAC[HT_DIRECT_RELINK]]);;

let HT_MINTERN = prove
 (ht_mintern_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let rule = ht_gintern_instance `ht_mhash cap named types nodes`
       `ht_proj_mask (ht_named_id named)` in
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC (rand(rator(rand(concl rule)))) THEN CONJ_TAC THENL
   [X_GEN_TAC `s:x86state` THEN BETA_TAC THEN REWRITE_TAC[ht_goutput;ht_moutput] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM (DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
       (X_CHOOSE_THEN `ns:num->ht_local->bool` (X_CHOOSE_THEN `ws:int64 list`
         (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`ns:num->ht_local->bool`;`ws:int64 list`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_MSTORE_GROW THEN
    MAP_EVERY EXISTS_TAC [`ks:int64 list`;`k:int64`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ht_mstore;ht_mmasks] THEN
    MATCH_MP_TAC (REWRITE_RULE[ht_gstore;ht_gmasks] rule) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_MHASH_SELECT THEN MAP_EVERY EXISTS_TAC [`ks:int64 list`;`t:ht_local`] THEN
    ASM_REWRITE_TAC[]]);;

let HT_MOUTPUT_EXTEND = prove
 (`!named types nodes ns t p cap base tbl masks s.
    (!i x. nodes i x ==> ns i x) /\
    (!i x. ns i x /\ ht_plain_local x ==> ?j. nodes j x) /\
    ht_moutput named types ns t p cap base tbl masks s
    ==> ht_moutput named types nodes t p cap base tbl masks s`,
  REWRITE_TAC[ht_moutput] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM (DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
    (X_CHOOSE_THEN `out:num->ht_local->bool` (X_CHOOSE_THEN `ws:int64 list` STRIP_ASSUME_TAC))) THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`out:num->ht_local->bool`;`ws:int64 list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HT_MOUTPUT_CLOSE = prove
 (`!nodes (ns:num->ht_local->bool) x i v k.
    nodes i x /\
    (!j u. ns j u /\ ht_plain_local u ==> u = ht_close v k x \/ ?h:num. nodes h u)
    ==> !j u. ns j u /\ ht_plain_local u ==> ?h:num. nodes h u`,
  MESON_TAC[HT_PLAIN_CLOSE]);;

let HT_MOUTPUT_PLAIN = prove
 (`!named nodes ns used t.
    ht_plain_prefix named nodes used /\ named (SUC used) t /\
    (!j u. ns j u /\ ht_plain_local u ==> u = ht_localize t [] \/ ?i. nodes i u)
    ==> ht_plain_prefix named ns (SUC used)`,
  REWRITE_TAC[ht_plain_prefix] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`;`x:ht_local`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (fun th -> MP_TAC (MP (SPECL [`i:num`;`x:ht_local`] th)
    (ASSUME `(ns:num->ht_local->bool) i x /\ ht_plain_local x`))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_TAC `h:num`)) THENL
   [MAP_EVERY EXISTS_TAC [`SUC used`;`t:term`] THEN ASM_REWRITE_TAC[LE_REFL];
    FIRST_X_ASSUM(MP_TAC o SPECL [`h:num`;`x:ht_local`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ARITH_RULE `j <= n ==> j <= SUC n`]]);;

let HT_MSTORE_EXTEND = prove
 (`!named types nodes ks p cap base tbl masks s ns ts.
    ht_codes named /\ ht_codes ns /\ ht_codes ts /\
    (!i x. named i x ==> ns i x) /\ (!i x. types i x ==> ts i x) /\
    ht_mstore named types nodes ks p cap base tbl masks s
    ==> ht_mstore ns ts nodes ks p cap base tbl masks s`,
  REWRITE_TAC[ht_mstore] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_LGRAPH_EXTEND THEN MAP_EVERY EXISTS_TAC
     [`named:num->term->bool`;`types:num->type->bool`] THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `ht_bucket (ht_mhash cap ns ts nodes) ks =
                  ht_bucket (ht_mhash cap named types nodes) ks` ASSUME_TAC THENL
     [REWRITE_TAC[ht_mhash] THEN MATCH_MP_TAC HT_DIRECT_REBASE THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `ht_codes (ts:num->type->bool)` THEN
        REWRITE_TAC[ht_codes] THEN ASM_MESON_TAC[];
        ASM_MESON_TAC[ht_graph]];
      ASM_MESON_TAC[HT_DIRECT_RELINK]];
    REWRITE_TAC[ht_mmasks] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ht_proj_mask (ht_named_id named) x = ht_proj_mask (ht_named_id ns) x`
     (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC HT_PROJ_MASK_EXTEND THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[HT_LGRAPH_COVER];
      FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_mmasks] o
        check (fun th -> fst(strip_comb(concl th)) = `ht_mmasks`)) THEN ASM_MESON_TAC[]]]);;
