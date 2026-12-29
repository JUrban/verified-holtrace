(* The actual pinned IND_SUC and IND_0 choose a successor and a
   fresh starting point in the model's countable ind domain. *)
needs "../proof/host_convert.ml";;

let ht_ind_fn = new_definition
 `ht_ind_fn (u:ht_cosmos) (e:num->A) =
    ht_host_choice u (ht_fmap u e e)
      (\f. ?z. (!x y. f x = f y <=> x = y) /\ (!x. ~(f x = z)))`;;

let ht_ind_root = new_definition
 `ht_ind_root (u:ht_cosmos) (e:num->A) =
    ht_host_choice u e
      (\z. (!x y. ht_ind_fn u e x = ht_ind_fn u e y <=> x = y) /\
           (!x. ~(ht_ind_fn u e x = z)))`;;

let ht_suc_code = REWRITE_RULE[GSYM ht_ind_fn] (ht_host_pin "IND_SUC" []);;
let ht_zero_code = REWRITE_RULE[GSYM ht_ind_root] (ht_host_pin "IND_0" [ht_suc_code]);;

let HT_HOST_OR = prove
 (`(\x y:bool. !r. (x ==> r) ==> (y ==> r) ==> r) = (\/)`,
  REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]);;

let ht_or_code = REWRITE_RULE[HT_HOST_OR] (ht_host_pin "\\/" []);;

let HT_HOST_INDIVIDUALS = prove
 (`!(u:ht_cosmos) (e:num->A).
    ht_universe_ok u /\ ht_emb u e ==>
    (!x y. ht_ind_fn u e x = ht_ind_fn u e y <=> x = y) /\
    (!x. ~(ht_ind_fn u e x = ht_ind_root u e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let use enc p = MP_TAC (ISPECL [`u:ht_cosmos`;enc;p] HT_HOST_CHOICE) THEN
                  ASM_SIMP_TAC[HT_EMB_FMAP] in
  use `ht_fmap (u:ht_cosmos) (e:num->A) e`
    `\f:num->num. ?z. (!x y. f x = f y <=> x = y) /\ (!x. ~(f x = z))` THEN
  ANTS_TAC THENL
   [MAP_EVERY EXISTS_TAC [`SUC`;`0`] THEN REWRITE_TAC[SUC_INJ;NOT_SUC];
    REWRITE_TAC[GSYM ht_ind_fn] THEN DISCH_TAC] THEN
  use `e:num->A`
    `\z. (!x y. ht_ind_fn (u:ht_cosmos) e x = ht_ind_fn u e y <=> x = y) /\
         (!x. ~(ht_ind_fn u e x = z))` THEN
  ASM_REWRITE_TAC[ht_ind_root] THEN MESON_TAC[]);;

let ht_orbit = new_recursive_definition num_RECURSION
 `(ht_orbit (f:num->num) z 0 = z) /\
  (ht_orbit f z (SUC n) = f (ht_orbit f z n))`;;

let HT_ORBIT_INJ = prove
 (`!f z. (!x y. f x = f y <=> x = y) /\ (!x. ~(f x = z))
     ==> !n m. ht_orbit f z n = ht_orbit f z m <=> n = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  MATCH_MP_TAC num_INDUCTION THEN ASM_REWRITE_TAC[ht_orbit;SUC_INJ;NOT_SUC] THEN
  ASM_MESON_TAC[]);;

let HT_ORBIT_ALL = prove
 (`!f z. (\a:num. !p. (!x. x = z \/ (?y. x = f y /\ p y) ==> p x) ==> p a) =
         (\a. ?n. a = ht_orbit f z n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN STRIP_TAC THENL
     [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[ht_orbit];
      EXISTS_TAC `SUC n` THEN ASM_REWRITE_TAC[ht_orbit]];
    DISCH_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN GEN_TAC THEN DISCH_TAC THEN
    SPEC_TAC (`n:num`,`n:num`) THEN INDUCT_TAC THEN REWRITE_TAC[ht_orbit] THEN ASM_MESON_TAC[]]);;

let ht_ncode = new_definition
 `ht_ncode (u:ht_cosmos) (e:num->A) n =
    e (ht_orbit (ht_ind_fn u e) (ht_ind_root u e) n)`;;

let HT_EMB_NUM = prove
 (`!(u:ht_cosmos) (e:num->A).
    ht_universe_ok u /\ ht_emb u e ==> ht_emb u (ht_ncode u e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_emb] THEN CONJ_TAC THENL
   [FIRST_ASSUM (MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [ht_universe_ok]) THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `ht_carrier (e:num->A)` THEN
    ASM_SIMP_TAC[HT_EMB_SMALL;SUBSET;HT_CARRIER_ALL;ht_ncode;HT_CARRIER_IN] THEN
    MESON_TAC[HT_CARRIER_IN;NOT_IN_EMPTY];
    REWRITE_TAC[ht_ncode] THEN
    MP_TAC (SPECL [`u:ht_cosmos`;`e:num->A`] HT_HOST_INDIVIDUALS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (ASSUME_TAC o REWRITE_RULE[ETA_AX] o MATCH_MP HT_ORBIT_INJ) THEN
    ASM_REWRITE_TAC[CONJUNCT2 (REWRITE_RULE[ht_emb]
      (ASSUME `ht_emb (u:ht_cosmos) (e:num->A)`))]]);;

let ht_num_rep_code = REWRITE_RULE[HT_ORBIT_ALL;ETA_AX]
  (ht_host_pin "NUM_REP" [ht_suc_code;ht_zero_code;ht_or_code]);;

let HT_HOST_REP = GEN_ALL(DISCH ht_host_hyp ht_num_rep_code);;
