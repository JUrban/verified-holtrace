(* The same live projection data serves operand validation, the
   archived theorem views and exact image comparison. *)
needs "../outer-proof/stable_s.ml";;
needs "../outer-proof/binary.ml";;

let ht_sa_live = new_definition
 `ht_sa_live pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl s <=>
    bytes_loaded s (word pc) ht_srule_mc /\
    read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
    read (memory :> bytes64 (word_add ctx (word 64))) s = wire /\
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

let ht_sa_live_args =
 [`pc:num`;`ctx:int64`;`slots:int64`;`cache:int64`;`wire:int64`;`base:int64`;`masks:int64`;
  `nodes:num->ht_local->bool`;`named:num->term->bool`;`types:num->type->bool`;`p:int64`;
  `tms:term list`;`cells:int64`;`ends:int64`;`i:num`;`n:num`;`used:num`;
  `db:(term list#term)list`;`ws:int64 list`;`nb:int64`;`tb:int64`;`names:num->string->bool`;
  `ts:int64 list`;`ks:int64 list`;`cap:num`;`tbl:int64`];;

let ht_sa_live_tm =
 `ht_sa_live pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl s`;;

let ht_sa_data_spec =
 `!pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl s.
    ht_sa_live pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl s ==>
    read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\
    read (memory :> bytes64 (word_add ctx (word 216))) s = base /\
    read (memory :> bytes64 (word_add ctx (word 248))) s = masks /\
    ht_mstore named types nodes ks (word_add ctx (word 216)) cap base tbl masks s /\
    ht_codes nodes /\ ht_codes types /\
    ht_sb_ready wire slots cache named types nodes tms s`;;

let HT_SA_DATA = prove
 (ht_sa_data_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sa_live] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ht_project_live;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
      ARITH_RULE `216+40=256`] o check (fun th -> fst(strip_comb(concl th)) = `ht_project_live`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ht_mstore;ht_graph;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
      ARITH_RULE `216+32=248`] o check (fun th -> fst(strip_comb(concl th)) = `ht_mstore`)) THEN
  FIRST_ASSUM(ASSUME_TAC o el 1 o CONJUNCTS o REWRITE_RULE[ht_dag] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_dag`)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SB_READY THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`ts:int64 list`;`ks:int64 list`;
      `word_add ctx (word 216):int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;
      `nb:int64`;`tb:int64`;`ws:int64 list`] THEN ASM_REWRITE_TAC[]);;

let ht_sa_image_spec =
 `!pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl s.
    ht_sa_live pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl s ==>
    ?f g. ht_encoded named cache (read memory s) f g /\ ht_sl_codes named nodes f`;;

let ht_sa_store_spec =
 `!pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl s m f g.
    ht_sa_live pc ctx slots cache wire base masks nodes named types p tms cells ends i n
        used db ws nb tb names ts ks cap tbl s /\
    ht_encoded named cache m f g /\ ht_sl_codes named nodes f ==>
    ht_sa_db cells ends used tms db slots types named ws nb tb wire names cache f g nodes s`;;

let ht_sa_live_vars =
 [`named:num->term->bool`;`names:num->string->bool`;`types:num->type->bool`;
  `nodes:num->ht_local->bool`;`ts:int64 list`;`ks:int64 list`;`cache:int64`;`wire:int64`;
  `word_add ctx (word 216):int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;`s:x86state`;
  `f:ht_local->int64`;`g:int64->ht_local`];;

let HT_SA_STORE = prove
 (ht_sa_store_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sa_live;ht_sa_db] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SPECL (ht_sa_live_vars @ [`m:int64->byte`]) HT_SA_COPY) THEN ASM_REWRITE_TAC[]);;

let HT_SA_IMAGE = prove
 (ht_sa_image_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP HT_SA_DATA th)) THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_sa_live] th)) THEN
  MP_TAC(SPECL [`ctx:int64`;`cap:num`;`base:int64`;`tbl:int64`;`masks:int64`;`cache:int64`;
       `wire:int64`;`named:num->term->bool`;`types:num->type->bool`;`ts:int64 list`;
       `nodes:num->ht_local->bool`;`ks:int64 list`;`names:num->string->bool`;`s:x86state`] HT_COMPLETE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(MP_TAC o MATCH_MP HT_ENCODED)] THEN
  ASM_REWRITE_TAC[UNWIND_THM1] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`f:ht_local->int64`;`g:int64->ht_local`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SPECL ht_sa_live_vars HT_SL_CODES) THEN ASM_REWRITE_TAC[]);;
