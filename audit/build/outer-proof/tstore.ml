(* The same live projection data serves operand validation, the
   archived theorem views and exact image comparison. *)
needs "../outer-proof/stable_t.ml";;

let ht_ta_live = new_definition
 `ht_ta_live pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s <=>
    bytes_loaded s (word pc) ht_trule_mc /\
    read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
    read (memory :> bytes64 (word_add ctx (word 64))) s = wire /\
    read (memory :> bytes64 (word_add ctx (word 96))) s = tslots /\
    ht_entries (ht_type_slot types) tys tws /\ ht_arena tslots tws s /\ LENGTH tys < 2 EXP 64 /\
    read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
    read (memory :> bytes64 (word_add ctx (word 160))) s = word i /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
    read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
    read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
    read (memory :> bytes64 (word_add ctx (word 288))) s = p /\
    ht_archive cells ends used tms db s /\ used <= 2 EXP 61 /\ LENGTH tms < 2 EXP 64 /\
    ht_entries (ht_reference types named) tms ws /\ ht_arena slots ws s /\
    ht_goal_graph nb tb wire names types named s /\ ht_dag names types named ts /\
    ht_project_live (word_add ctx (word 216)) cap base tbl masks cache wire named types ts nodes ks
       (LENGTH ts) s /\ cap < 2 EXP 31`;;

let ht_ta_live_args =
 [`pc:num`;`ctx:int64`;`slots:int64`;`cache:int64`;`wire:int64`;`base:int64`;`masks:int64`;
  `nodes:num->ht_local->bool`;`named:num->term->bool`;`types:num->type->bool`;`p:int64`;
  `tms:term list`;`cells:int64`;`ends:int64`;`i:num`;`n:num`;`used:num`;
  `db:(term list#term)list`;`ws:int64 list`;`nb:int64`;`tb:int64`;`names:num->string->bool`;
  `ts:int64 list`;`ks:int64 list`;`cap:num`;`tbl:int64`;`tys:type list`;`tslots:int64`;`tws:int64 list`];;

let ht_ta_live_tm =
 `ht_ta_live pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s`;;

let ht_ta_data_spec =
 `!pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s.
    ht_ta_live pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s ==>
    read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\
    read (memory :> bytes64 (word_add ctx (word 216))) s = base /\
    read (memory :> bytes64 (word_add ctx (word 248))) s = masks /\
    ht_mstore named types nodes ks (word_add ctx (word 216)) cap base tbl masks s /\
    ht_codes names /\ ht_codes types /\
    ht_tb_ready tb tslots types tys s`;;

let HT_TA_DATA = prove
 (ht_ta_data_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ta_live] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ht_project_live;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
      ARITH_RULE `216+40=256`] o check (fun th -> fst(strip_comb(concl th)) = `ht_project_live`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ht_mstore;ht_graph;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
      ARITH_RULE `216+32=248`] o check (fun th -> fst(strip_comb(concl th)) = `ht_mstore`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HT_DAG_GRAPH] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_dag`)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TA_READY THEN
  MAP_EVERY EXISTS_TAC [`nb:int64`;`wire:int64`;`names:num->string->bool`;
      `named:num->term->bool`;`tws:int64 list`] THEN ASM_REWRITE_TAC[]);;

let ht_ta_image_spec =
 `!pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s.
    ht_ta_live pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s ==>
    ?f g. ht_encoded named cache (read memory s) f g /\ ht_sl_codes named nodes f`;;

let ht_ta_store_spec =
 `!pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s m f g.
    ht_ta_live pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl tys tslots tws s /\
    ht_encoded named cache m f g /\ ht_sl_codes named nodes f ==>
    ht_sa_db cells ends used tms db slots types named ws nb tb wire names cache f g nodes s`;;

let HT_TA_STORE = prove
 (ht_ta_store_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ta_live;ht_sa_db] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SPECL (ht_sa_live_vars @ [`m:int64->byte`]) HT_SA_COPY) THEN ASM_REWRITE_TAC[]);;

let HT_TA_IMAGE = prove
 (ht_ta_image_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP HT_TA_DATA th)) THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_ta_live] th)) THEN
  MP_TAC(SPECL [`ctx:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;`cache:int64`;
       `wire:int64`;`named:num->term->bool`;`types:num->type->bool`;`ts:int64 list`;
       `nodes:num->ht_local->bool`;`ks:int64 list`;`names:num->string->bool`;`s:x86state`] HT_COMPLETE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(MP_TAC o MATCH_MP HT_ENCODED)] THEN
  ASM_REWRITE_TAC[UNWIND_THM1] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`f:ht_local->int64`;`g:int64->ht_local`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SPECL ht_sa_live_vars HT_SL_CODES) THEN ASM_REWRITE_TAC[]);;
