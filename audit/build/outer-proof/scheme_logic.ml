(* A successful continuation can complete the assignments already
   made by appending more pairs. First-match lookup preserves every
   earlier constraint, including a variable mapped to itself. Only
   newly chosen bindings have to exclude the raw type marker. *)
needs "../outer-proof/scheme_state.ml";;

let ht_poly_sat = new_definition
 `ht_poly_sat il pending <=>
    ?k. ALL (\p. ~(FST p = Ind)) k /\
        ALL (\p. TYPE_SUBST (APPEND il k) (SND p) = FST p) pending`;;

let HT_POLY_REV = prove
 (`!il v k. REV_ASSOCD v (APPEND il k) v =
     if MEM v (MAP SND il) then REV_ASSOCD (v:type) il v else REV_ASSOCD v k v`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;HT_TM_REV;MEM;MAP] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `v = SND(h:type#type)` THEN
  FIRST_X_ASSUM (fun th -> if is_neg(concl th)
    then REWRITE_TAC[th;ONCE_REWRITE_RULE[EQ_SYM_EQ] th] else REWRITE_TAC[th]));;

let HT_POLY_PASS = prove
 (`!il pending l r. (!k. TYPE_SUBST (APPEND il k) l = r) /\ ht_poly_sat il pending
    ==> ht_poly_sat il (APPEND pending [(r,l)])`,
  REWRITE_TAC[ht_poly_sat;ALL_APPEND;ALL] THEN MESON_TAC[]);;

let HT_POLY_HIT = prove
 (`!il pending l r.
    (!k. TYPE_SUBST k l = REV_ASSOCD l k l) /\ MEM l (MAP SND il) /\
    REV_ASSOCD l il l = r /\ ht_poly_sat il pending
    ==> ht_poly_sat il (APPEND pending [(r,l)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_POLY_PASS THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN ONCE_REWRITE_TAC[HT_POLY_REV] THEN ASM_REWRITE_TAC[]);;

let HT_POLY_MISS = prove
 (`!il pending l r.
    (!k. TYPE_SUBST k l = REV_ASSOCD l k l) /\ ~(MEM l (MAP SND il)) /\
    ~(r = Ind) /\ ht_poly_sat (APPEND il [(r,l)]) pending
    ==> ht_poly_sat il (APPEND pending [(r,l)])`,
  REWRITE_TAC[ht_poly_sat;ALL_APPEND;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `APPEND [(r:type,l:type)] k` THEN ASM_REWRITE_TAC[APPEND_ASSOC] THEN
  ONCE_REWRITE_TAC[GSYM APPEND_ASSOC] THEN ONCE_REWRITE_TAC[HT_POLY_REV] THEN
  ASM_REWRITE_TAC[APPEND;HT_TM_REV;ALL]);;

let HT_POLY_FUN = prove
 (`!il pending m n u v.
    ht_poly_sat il (APPEND (APPEND pending [(u,m)]) [(v,n)])
    ==> ht_poly_sat il (APPEND pending [(Fun u v,Fun m n)])`,
  REWRITE_TAC[ht_poly_sat;ALL_APPEND;ALL;TYPE_SUBST;type_INJ] THEN MESON_TAC[]);;

let HT_POLY_ROOT = prove
 (`!l r. ht_poly_sat [] [(r,l)] <=> ?k. ALL (\p. ~(FST p = Ind)) k /\ TYPE_SUBST k l = r`,
  REWRITE_TAC[ht_poly_sat;APPEND;ALL]);;

let HT_POLY_LAST = prove
 (`!ll:(type#type)list. ll = [] \/ ?rest x y. ll = APPEND rest [(y,x)]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[] THEN FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [DISJ2_TAC THEN EXISTS_TAC `[]:(type#type)list` THEN
    MAP_EVERY EXISTS_TAC [`SND(h:type#type)`;`FST(h:type#type)`] THEN ASM_REWRITE_TAC[APPEND];
    DISJ2_TAC THEN FIRST_X_ASSUM STRIP_ASSUME_TAC THEN EXISTS_TAC `CONS (h:type#type) rest` THEN
    MAP_EVERY EXISTS_TAC [`x:type`;`y:type`] THEN ASM_REWRITE_TAC[APPEND]]);;
