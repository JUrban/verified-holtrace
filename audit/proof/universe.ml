(* The object logic's semantic universe is a parameter. Elements can
   code total functions on a small domain. Outside their domain,
   application returns a distinguished non-element. Nothing here
   postulates a universe in the host logic. *)
needs "../proof/plain_theory.ml";;

let ht_usmall = new_definition
 `ht_usmall (s:(A->bool)->bool,l:(A->bool)->(A->A)->A,p:A->A->A,b:bool->A,z:A) = s`;;
let ht_ulam = new_definition
 `ht_ulam (s:(A->bool)->bool,l:(A->bool)->(A->A)->A,p:A->A->A,b:bool->A,z:A) = l`;;
let ht_uapp = new_definition
 `ht_uapp (s:(A->bool)->bool,l:(A->bool)->(A->A)->A,p:A->A->A,b:bool->A,z:A) = p`;;
let ht_bit = new_definition
 `ht_bit (s:(A->bool)->bool,l:(A->bool)->(A->A)->A,p:A->A->A,b:bool->A,z:A) = b`;;
let ht_void = new_definition
 `ht_void (s:(A->bool)->bool,l:(A->bool)->(A->A)->A,p:A->A->A,b:bool->A,z:A) = z`;;

new_type_abbrev("ht_cosmos",`:((A->bool)->bool)#((A->bool)->(A->A)->A)#(A->A->A)#(bool->A)#A`);;

let ht_ubool = new_definition
 `ht_ubool (u:ht_cosmos) = IMAGE (ht_bit u) UNIV`;;

let ht_uspace = new_definition
 `ht_uspace (u:ht_cosmos) s t = {ht_ulam u s f |f| !x. x IN s ==> f x IN t}`;;

let ht_universe_ok = new_definition
 `ht_universe_ok (u:ht_cosmos) <=>
    (!s. ht_usmall u s ==> ~(s = {}) /\ ~(ht_void u IN s)) /\
    (!s t. ht_usmall u s /\ t SUBSET s /\ ~(t = {}) ==> ht_usmall u t) /\
    ht_usmall u (ht_ubool u) /\
    (!p q. ht_bit u p = ht_bit u q <=> (p <=> q)) /\
    (!s t. ht_usmall u s /\ ht_usmall u t ==> ht_usmall u (ht_uspace u s t)) /\
    (!s f g. ht_usmall u s /\ (!x. x IN s ==> f x = g x)
             ==> ht_ulam u s f = ht_ulam u s g) /\
    (!s f x. ht_usmall u s ==>
       ht_uapp u (ht_ulam u s f) x = if x IN s then f x else ht_void u) /\
    (!x. ht_uapp u (ht_void u) x = ht_void u)`;;

let HT_BIT_IN = prove
 (`!(u:ht_cosmos) p. ht_bit u p IN ht_ubool u`,
  REWRITE_TAC[ht_ubool;IN_IMAGE;IN_UNIV] THEN MESON_TAC[]);;

let HT_USPACE_IN = prove
 (`!(u:ht_cosmos) f s t. (!x. x IN s ==> f x IN t) ==> ht_ulam u s f IN ht_uspace u s t`,
  REWRITE_TAC[ht_uspace;IN_ELIM_THM] THEN MESON_TAC[]);;

let HT_UAPP_IN = prove
 (`!(u:ht_cosmos) s t f x. ht_universe_ok u /\ ht_usmall u s /\ f IN ht_uspace u s t /\ x IN s ==>
      ht_uapp u f x IN t`,
  REWRITE_TAC[ht_uspace;IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `ht_universe_ok (u:ht_cosmos)` THEN REWRITE_TAC[ht_universe_ok] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let ht_uequal = new_definition
 `ht_uequal (u:ht_cosmos) s = ht_ulam u s (\x. ht_ulam u s (\y. ht_bit u (x = y)))`;;

let ht_uselect = new_definition
 `ht_uselect (u:ht_cosmos) s = ht_ulam u (ht_uspace u s (ht_ubool u))
    (\f. @x. x IN s /\ ((?y. y IN s /\ ht_uapp u f y = ht_bit u T) ==>
                        ht_uapp u f x = ht_bit u T))`;;

let HT_UEQUAL_IN = prove
 (`!(u:ht_cosmos) s. ht_uequal u s IN ht_uspace u s (ht_uspace u s (ht_ubool u))`,
  REWRITE_TAC[ht_uequal] THEN REPEAT GEN_TAC THEN MATCH_MP_TAC HT_USPACE_IN THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC HT_USPACE_IN THEN REWRITE_TAC[HT_BIT_IN]);;

let HT_UCHOOSE = prove
 (`!(s:A->bool) P. ~(s = {}) ==>
     (@x. x IN s /\ ((?y. y IN s /\ P y) ==> P x)) IN s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_TAC THEN W(fun (_,g) ->
    MP_TAC (BETA_RULE(ISPEC (rand(lhand g)) SELECT_AX))) THEN ASM_MESON_TAC[]);;

let HT_USELECT_IN = prove
 (`!(u:ht_cosmos) s. ht_universe_ok u /\ ht_usmall u s ==>
       ht_uselect u s IN ht_uspace u (ht_uspace u s (ht_ubool u)) s`,
  REWRITE_TAC[ht_uselect] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_USPACE_IN THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC (BETA_RULE (ISPECL [`s:A->bool`;`\x:A. ht_uapp (u:ht_cosmos) f x = ht_bit u T`] HT_UCHOOSE)) THEN
  UNDISCH_TAC `ht_universe_ok (u:ht_cosmos)` THEN REWRITE_TAC[ht_universe_ok] THEN
  DISCH_THEN(MP_TAC o SPEC `s:A->bool` o CONJUNCT1) THEN ASM_SIMP_TAC[]);;

let HT_UEQUAL = prove
 (`!(u:ht_cosmos) s x y. ht_universe_ok u /\ ht_usmall u s ==>
      ht_uapp u (ht_uapp u (ht_uequal u s) x) y =
        if x IN s /\ y IN s then ht_bit u (x = y) else ht_void u`,
  REWRITE_TAC[ht_universe_ok;ht_uequal] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;
