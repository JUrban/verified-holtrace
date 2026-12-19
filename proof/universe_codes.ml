(* Relative construction of the universe interface. Small nonempty
   subsets exclude the code of the empty relation. All graphs on a
   small domain have codes, even for functions with unrestricted range. *)
needs "Library/card.ml";;
needs "../proof/universe.ml";;

let ht_card_bound = new_definition
 `ht_card_bound (k:J->bool) <=>
    INFINITE k /\ (!s:J->bool. s <_c k ==> {t | t SUBSET s} <_c k)`;;

let ht_graph_codes = new_definition
 `ht_graph_codes (k:J->bool) (e:(A#A->bool)->A) <=>
    !g h. g <_c k /\ h <_c k /\ e g = e h ==> g = h`;;

let ht_ugraph = new_definition
 `ht_ugraph s (f:A->A) = IMAGE (\x. (x,f x)) s`;;

let ht_udecode = new_definition
 `ht_udecode (k:J->bool) (e:(A#A->bool)->A) a = @g. g <_c k /\ e g = a`;;

let ht_gread = new_definition
 `ht_gread k e a x =
    if ?y. (x,y) IN ht_udecode k e a
    then @y. (x,y) IN ht_udecode k e a
    else e {}`;;

let HT_UDECODE = prove
 (`!k:J->bool. !e:(A#A->bool)->A. !g.
    ht_graph_codes k e /\ g <_c k ==> ht_udecode k e (e g) = g`,
  REWRITE_TAC[ht_graph_codes;ht_udecode] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[]);;

let HT_UGRAPH_SMALL = prove
 (`!k:J->bool. !s (f:A->A). s <_c k ==> ht_ugraph s f <_c k`,
  REWRITE_TAC[ht_ugraph] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC CARD_LET_TRANS `s:A->bool` THEN ASM_REWRITE_TAC[CARD_LE_IMAGE]);;

let HT_UGRAPH_IN = prove
 (`!x y s (f:A->A). (x,y) IN ht_ugraph s f <=> x IN s /\ f x = y`,
  REWRITE_TAC[ht_ugraph;IN_IMAGE;PAIR_EQ] THEN MESON_TAC[]);;

let HT_GREAD = prove
 (`!k:J->bool. !e:(A#A->bool)->A. !s f x.
    ht_graph_codes k e /\ s <_c k ==>
    ht_gread k e (e (ht_ugraph s f)) x = if x IN s then f x else e {}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ht_gread;HT_UDECODE;HT_UGRAPH_SMALL;HT_UGRAPH_IN] THEN
  ASM_CASES_TAC `(x:A) IN s` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[SELECT_AX]);;

let HT_GREAD_VOID = prove
 (`!k:J->bool. !e:(A#A->bool)->A. !x.
    ht_graph_codes k e /\ INFINITE k ==> ht_gread k e (e {}) x = e {}`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ht_gread;HT_UDECODE;CARD_LT_FINITE_INFINITE;FINITE_EMPTY;NOT_IN_EMPTY]);;

let HT_CARD_POWER = prove
 (`!k:J->bool. !s:A->bool.
    ht_card_bound k /\ s <_c k ==> {t | t SUBSET s} <_c k`,
  REWRITE_TAC[ht_card_bound] THEN REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[CARD_LE_EQ_SUBSET] (MATCH_MP CARD_LT_IMP_LE
    (ASSUME `(s:A->bool) <_c (k:J->bool)`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:J->bool` STRIP_ASSUME_TAC) THEN
  TRANS_TAC CARD_LET_TRANS `{t | t SUBSET (u:J->bool)}` THEN
  CONJ_TAC THENL [MATCH_MP_TAC CARD_LE_POWERSET THEN ASM_MESON_TAC[CARD_EQ_IMP_LE];ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN TRANS_TAC CARD_LET_TRANS `s:A->bool` THEN
  ASM_MESON_TAC[CARD_EQ_IMP_LE;CARD_EQ_SYM]);;

let HT_UGRAPH_SPACE = prove
 (`!k:J->bool. !e:(A#A->bool)->A. !s t.
    ht_card_bound k /\ s <_c k /\ t <_c k ==>
    {e (ht_ugraph s f) |f| !x. x IN s ==> f x IN t} <_c k`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC CARD_LET_TRANS `{g | g SUBSET ((s:A->bool) *_c (t:A->bool))}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_LE_IMAGE_GEN THEN
    EXISTS_TAC `e:(A#A->bool)->A` THEN
    REWRITE_TAC[SUBSET;FORALL_IN_GSPEC;IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `ht_ugraph s (f:A->A)` THEN
    ASM_SIMP_TAC[IN_ELIM_THM;SUBSET;ht_ugraph;FORALL_IN_IMAGE;mul_c;IN_ELIM_PAIR_THM;PAIR_EQ] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC HT_CARD_POWER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CARD_MUL_LT_INFINITE THEN ASM_MESON_TAC[ht_card_bound]]);;

let ht_umark = new_definition
 `ht_umark (e:(A#A->bool)->A) x = e {(x,x)}`;;

let HT_UMARK = prove
 (`!k:J->bool. !e:(A#A->bool)->A. ht_graph_codes k e /\ INFINITE k ==>
    (!x. ~(ht_umark e x = e {})) /\
    (!x y. ht_umark e x = ht_umark e y <=> x = y)`,
  REWRITE_TAC[ht_graph_codes;ht_umark] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `({}:A#A->bool) <_c (k:J->bool) /\ !x:A. {(x,x)} <_c k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_LT_FINITE_INFINITE;FINITE_EMPTY;FINITE_SING];
    ASM_MESON_TAC[NOT_INSERT_EMPTY;SET_RULE `{x} = {y} <=> x = y`;PAIR_EQ]]);;

let ht_ucosmos = new_definition
 `ht_ucosmos (k:J->bool) (e:(A#A->bool)->A) (b:bool->A):ht_cosmos =
    ((\s. s <_c k /\ ~(s = {}) /\ ~(e {} IN s)),
     (\s f. e (ht_ugraph s f)),ht_gread k e,ht_umark e o b,e {})`;;

let HT_UGRAPH_EXT = prove
 (`!s (f:A->A) g. (!x. x IN s ==> f x = g x) ==> ht_ugraph s f = ht_ugraph s g`,
  REWRITE_TAC[EXTENSION;FORALL_PAIR_THM;HT_UGRAPH_IN] THEN MESON_TAC[]);;

let HT_UGRAPH_NONEMPTY = prove
 (`!k:J->bool. !e:(A#A->bool)->A. !s f.
    ht_graph_codes k e /\ INFINITE k /\ s <_c k /\ ~(s = {}) ==>
    ~(e (ht_ugraph s f) = e {})`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `ht_ugraph s (f:A->A) = {}` MP_TAC THENL
   [FIRST_ASSUM (MATCH_MP_TAC o REWRITE_RULE[ht_graph_codes] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_graph_codes:(J->bool)->((A#A->bool)->A)->bool`)) THEN
    ASM_SIMP_TAC[HT_UGRAPH_SMALL;CARD_LT_FINITE_INFINITE;FINITE_EMPTY];
    ASM_REWRITE_TAC[ht_ugraph;IMAGE_EQ_EMPTY]]);;

let HT_UCOSMOS = prove
 (`!k:J->bool. !e:(A#A->bool)->A. !b:bool->A.
    ht_card_bound k /\ ht_graph_codes k e /\ (!p q. b p = b q ==> (p <=> q))
    ==> ht_universe_ok (ht_ucosmos k e b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `INFINITE(k:J->bool)` ASSUME_TAC THENL [ASM_MESON_TAC[ht_card_bound];ALL_TAC] THEN
  MP_TAC(ISPECL [`k:J->bool`;`e:(A#A->bool)->A`] HT_UMARK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ht_universe_ok;ht_ubool;ht_uspace;ht_ucosmos;ht_usmall;ht_bit;ht_void;ht_ulam;ht_uapp] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [TRANS_TAC CARD_LET_TRANS `s:A->bool` THEN ASM_SIMP_TAC[CARD_LE_SUBSET];
      ASM SET_TAC[]];
    MATCH_MP_TAC CARD_LT_FINITE_INFINITE THEN ASM_SIMP_TAC[FINITE_IMAGE;FINITE_BOOL];
    REWRITE_TAC[IMAGE_EQ_EMPTY;UNIV_NOT_EMPTY];
    ASM_REWRITE_TAC[IN_IMAGE;o_THM] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HT_UGRAPH_SPACE THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `~((t:A->bool) = {})` THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      DISCH_THEN(X_CHOOSE_TAC `y:A`) THEN EXISTS_TAC `(e:(A#A->bool)->A) (ht_ugraph s (\x:A. y:A))` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `\x:A. y:A` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[HT_UGRAPH_NONEMPTY]];
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC HT_UGRAPH_EXT THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_GREAD THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[HT_GREAD_VOID]]);;

let HT_UCONSTRUCT = prove
 (`!k:J->bool. ht_card_bound k /\ INFINITE(:A) /\
    {g:A#A->bool | g <_c k} <=_c (:A) ==>
    ?u:ht_cosmos. ht_universe_ok u /\
      (!s. ht_usmall u s <=> s <_c k /\ ~(s = {}) /\ ~(ht_void u IN s))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(:bool) <=_c (:A)` MP_TAC THENL
   [ASM_SIMP_TAC[CARD_LE_FINITE_INFINITE;FINITE_BOOL];ALL_TAC] THEN
  UNDISCH_TAC `{g:A#A->bool | g <_c (k:J->bool)} <=_c (:A)` THEN
  REWRITE_TAC[le_c;IN_UNIV;IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:(A#A->bool)->A`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b:bool->A`) THEN
  EXISTS_TAC `ht_ucosmos (k:J->bool) e (b:bool->A)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC HT_UCOSMOS THEN ASM_REWRITE_TAC[ht_graph_codes];
    REWRITE_TAC[ht_ucosmos;ht_usmall;ht_void]]);;

let HT_UFINITE_GRAPH = prove
 (`INFINITE(:A) ==> {g:A#A->bool | FINITE g} <=_c (:A)`,
  DISCH_TAC THEN
  SUBGOAL_THEN `(:A#A) =_c (:A)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP CARD_SQUARE_INFINITE (ASSUME `INFINITE(:A)`)) THEN
    REWRITE_TAC[mul_c;GSYM CROSS;CROSS_UNIV];ALL_TAC] THEN
  TRANS_TAC CARD_LE_TRANS `(:A#A)` THEN
  ASM_SIMP_TAC[CARD_EQ_IMP_LE] THEN
  MATCH_MP_TAC CARD_EQ_IMP_LE THEN
  MP_TAC(ISPEC `(:A#A)` CARD_EQ_FINITE_SUBSETS) THEN
  ASM_SIMP_TAC[SUBSET_UNIV;MATCH_MP CARD_EQ_INFINITE (CONJ (ASSUME `INFINITE(:A)`)
    (ASSUME `(:A#A) =_c (:A)`))]);;

let HT_FINITE_UNIVERSE = prove
 (`?u:((num->bool)->bool)#((num->bool)->(num->num)->num)#(num->num->num)#(bool->num)#num.
      ht_universe_ok u /\
      (!s. ht_usmall u s <=> FINITE s /\ ~(s = {}) /\ ~(ht_void u IN s))`,
  MP_TAC(ISPEC `(:num)` (INST_TYPE [`:num`,`:A`] HT_UCONSTRUCT)) THEN
  REWRITE_TAC[GSYM FINITE_CARD_LT;ht_card_bound] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY (MATCH_ACCEPT_TAC FINITE_POWERSET) THEN
    TRY (MATCH_MP_TAC HT_UFINITE_GRAPH) THEN REWRITE_TAC[INFINITE_CARD_LE;CARD_LE_REFL];
    REWRITE_TAC[]]);;

let HT_FINITE_DOMAIN = prove
 (`?u:((num->bool)->bool)#((num->bool)->(num->num)->num)#(num->num->num)#(bool->num)#num.
      ht_universe_ok u /\ (?s. ht_usmall u s) /\ (!s. ht_usmall u s ==> FINITE s)`,
  MP_TAC HT_FINITE_UNIVERSE THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `u:((num->bool)->bool)#((num->bool)->(num->num)->num)#(num->num->num)#(bool->num)#num` THEN
  STRIP_TAC THEN ASM_MESON_TAC[ht_universe_ok]);;
