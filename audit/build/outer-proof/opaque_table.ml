(* The index stores one-based physical term slots, not type IDs.
   To use a nonzero entry one must re-read the declaration and compare
   its name. Soundness requires only a one-way invariant on the table. *)
needs "../outer-proof/opaque_address.ml";;

let ht_od_record = new_definition
 `ht_od_record env tms (u:int64) <=>
    u = word 0 \/ ?i name rhs.
       u = word(SUC i) /\ SUC i < 2 EXP 64 /\ ~(name = "") /\
       ht_origin env name = SOME rhs /\
       ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs)`;;

let ht_od_table = new_definition
 `ht_od_table ptr nc env tms s <=>
    !j. j <= nc ==> ht_od_record env tms (read (memory :> bytes64 (ht_cell ptr j)) s)`;;

let HT_OD_EMPTY = prove
 (`!ptr nc s. (!j. j <= nc ==> read (memory :> bytes64 (ht_cell ptr j)) s = word 0)
     ==> ht_od_table ptr nc [] [] s`,
  SIMP_TAC[ht_od_table;ht_od_record]);;

let HT_OD_PRESERVE = prove
 (`!ptr nc env tms s t. ht_od_table ptr nc env tms s /\
    ht_same_words (ptr,8*SUC nc) s t ==> ht_od_table ptr nc env tms t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_od_table;ht_same_words;ht_cell] THEN
  STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `j <= nc ==> 8 * j + 8 <= 8 * SUC nc`]);;

let HT_OD_GROW = prove
 (`!ptr nc env tms s tm. ht_od_table ptr nc env tms s ==> ht_od_table ptr nc env (CONS tm tms) s`,
  REWRITE_TAC[ht_od_table;ht_od_record] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `j:num`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`i:num`;`name:string`;`rhs:term`] THEN ASM_SIMP_TAC[HT_SLOT_EXTEND]);;

let HT_OD_INSERT = prove
 (`!ptr nc env tms s t name rhs i j.
    ht_od_table ptr nc env tms s /\ ht_fresh env name /\ SUC i < 2 EXP 64 /\
    ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs) /\
    read (memory :> bytes64 (ht_cell ptr j)) t = word(SUC i) /\
    (!k. k <= nc /\ ~(k = j) ==> read (memory :> bytes64 (ht_cell ptr k)) t =
                                    read (memory :> bytes64 (ht_cell ptr k)) s)
    ==> ht_od_table ptr nc (CONS (name,rhs) env) tms t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_od_table] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "prior") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_CASES_TAC `k:num = j` THENL
   [REWRITE_TAC[ht_od_record] THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`i:num`;`name:string`;`rhs:term`] THEN
    ASM_REWRITE_TAC[ht_origin] THEN ASM_MESON_TAC[ht_fresh];
    REMOVE_THEN "prior" (MP_TAC o SPEC `k:num`) THEN ASM_SIMP_TAC[ht_od_record] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`i':num`;`name':string`;`rhs':term`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_OLD_ORIGIN]]);;
