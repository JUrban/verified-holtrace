(* The cardinal assumptions in the proposed infinite variant of
   HOL Light Model/modelset.ml, using the power clause only on J itself.
   The carrier is the power set of J. This gives room for small graphs
   even when the size bound is singular. *)
needs "../proof/universe_codes.ml";;
needs "../proof/host_fermat.ml";;

let HT_UPOWER_CODES = prove
 (`INFINITE(:J) ==>
    {g:(J->bool)#(J->bool)->bool | g <_c (:J)} <=_c (:J->bool)`,
  DISCH_TAC THEN
  SUBGOAL_THEN `(:J) <=_c (:J->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_LT_IMP_LE THEN MATCH_ACCEPT_TAC CANTOR_THM_UNIV;ALL_TAC] THEN
  SUBGOAL_THEN `INFINITE(:J->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CARD_LE_INFINITE];ALL_TAC] THEN
  SUBGOAL_THEN `(:(J->bool)#(J->bool)) =_c (:J->bool)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP CARD_SQUARE_INFINITE (ASSUME `INFINITE(:J->bool)`)) THEN
    REWRITE_TAC[mul_c;GSYM CROSS;CROSS_UNIV];ALL_TAC] THEN
  SUBGOAL_THEN `INFINITE(:(J->bool)#(J->bool))` ASSUME_TAC THENL
   [ASM_MESON_TAC[CARD_EQ_INFINITE];ALL_TAC] THEN
  SUBGOAL_THEN `(:J) <=_c (:(J->bool)#(J->bool))` ASSUME_TAC THENL
   [TRANS_TAC CARD_LE_TRANS `(:J->bool)` THEN ASM_MESON_TAC[CARD_EQ_SYM;CARD_EQ_IMP_LE];
    ALL_TAC] THEN
  TRANS_TAC CARD_LE_TRANS
   `{g:(J->bool)#(J->bool)->bool | g SUBSET UNIV /\ g <=_c (:J)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_LE_SUBSET THEN
    SIMP_TAC[SUBSET;IN_ELIM_THM;SUBSET_UNIV;CARD_LT_IMP_LE];ALL_TAC] THEN
  MATCH_MP_TAC CARD_EQ_IMP_LE THEN
  TRANS_TAC CARD_EQ_TRANS `(:(J->bool)#(J->bool)) ^_c (:J)` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`(:(J->bool)#(J->bool))`;`(:J)`] CARD_EQ_LIMITED_POWERSET) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`(:(J->bool)#(J->bool))`;`(:J)`] CARD_EXP_ABSORB) THEN
    ASM_SIMP_TAC[CARD_EXP_UNIV;CARD_LE_FINITE_INFINITE;FINITE_BOOL;CARD_EQ_IMP_LE]]);;

let HT_UINHABIT = prove
 (`!(u:ht_cosmos) (k:J->bool). INFINITE (:A) /\ (:num) <_c k /\
    (!s. ht_usmall u s <=> s <_c k /\ ~(s = {}) /\ ~(ht_void u IN s))
    ==> ?i. ht_usmall u i /\ INFINITE i`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [INFINITE_CARD_LE] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [CARD_LE_EQ_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t DELETE ht_void (u:ht_cosmos)` THEN
  SUBGOAL_THEN `INFINITE(t DELETE ht_void (u:ht_cosmos))` ASSUME_TAC THENL
   [REWRITE_TAC[INFINITE;FINITE_DELETE] THEN REWRITE_TAC[GSYM INFINITE] THEN
    ASM_SIMP_TAC[INFINITE_CARD_LE;CARD_EQ_IMP_LE];ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_DELETE] THEN CONJ_TAC THENL
   [TRANS_TAC CARD_LET_TRANS `(:num)` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC CARD_LE_TRANS `t:A->bool` THEN
    SIMP_TAC[CARD_LE_SUBSET;DELETE_SUBSET] THEN
    MATCH_MP_TAC CARD_EQ_IMP_LE THEN ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[INFINITE;FINITE_EMPTY]]);;

let HT_HARRISON_UNIVERSE = prove
 (`INFINITE(:D) /\ (:D) <_c (:J) /\
   (!s:J->bool. s <_c (:J) ==> {t | t SUBSET s} <_c (:J))
   ==> ?u i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE (i:(J->bool)->bool)`,
  STRIP_TAC THEN
  SUBGOAL_THEN `(:num) <_c (:J)` ASSUME_TAC THENL
   [TRANS_TAC CARD_LET_TRANS `(:D)` THEN ASM_REWRITE_TAC[GSYM INFINITE_CARD_LE];ALL_TAC] THEN
  SUBGOAL_THEN `INFINITE(:J)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INFINITE_CARD_LE;CARD_LT_IMP_LE];ALL_TAC] THEN
  SUBGOAL_THEN `INFINITE(:J->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPECL [`(:J)`;`(:J->bool)`] CARD_LE_INFINITE) THEN
    ASM_SIMP_TAC[CARD_LT_IMP_LE;CANTOR_THM_UNIV];ALL_TAC] THEN
  MP_TAC(ISPEC `(:J)` (INST_TYPE [`:J->bool`,`:A`] HT_UCONSTRUCT)) THEN
  ASM_SIMP_TAC[ht_card_bound;HT_UPOWER_CODES] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC (INST_TYPE [`:J->bool`,`:A`] HT_UINHABIT) THEN
    EXISTS_TAC `(:J)` THEN ASM_REWRITE_TAC[]]);;

let HT_HARRISON_ARITH = prove
 (`!bs ds. ht_flt_check bs = SOME ds ==>
    INFINITE(:D) /\ (:D) <_c (:J) /\
    (!s:J->bool. s <_c (:J) ==> {t | t SUBSET s} <_c (:J)) ==>
    (!n x y z:num.
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n))`,
  REPEAT GEN_TAC THEN DISCH_THEN (MP_TAC o MATCH_MP
    (INST_TYPE [`:J->bool`,`:A`] HT_FLT_CHECK_ARITH)) THEN
  DISCH_TAC THEN DISCH_THEN (MP_TAC o MATCH_MP HT_HARRISON_UNIVERSE) THEN
  ASM_MESON_TAC[]);;
