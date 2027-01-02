(* Relation between a single theorem-producing step and the old
   archive. db stores the views of premises and their finite contexts.
   Both lemma encodings have the same meaning after matching. *)
needs "../proof/fast_context.ml";;
needs "../proof/fast_scope.ml";;

let ht_fast_supplies = new_definition
 `ht_fast_supplies db (g:ht_view_tm->bool) (p:ht_view_tm) <=> ?k. db k p /\ k SUBSET g`;;

let ht_fast_premises = new_definition
 `ht_fast_premises db h sub g <=>
    !p. p IN h ==> ht_view_subst sub p IN g \/ ht_fast_supplies db g (ht_view_subst sub p)`;;

let ht_fast_finish = new_definition
 `ht_fast_finish db g t q <=>
    t = q \/ (?p. t = ht_plain_eq HBoolT p q /\ ht_fast_supplies db g p)`;;

let ht_fast_infer_RULES,ht_fast_infer_INDUCT,ht_fast_infer_CASES =
 new_inductive_definition
 `(!p. ht_authorized axs es p ==> ht_fast_infer axs es db {} p) /\
  (!a t. ht_pgood es t a ==> ht_fast_infer axs es db {}
            (ht_plain_eq a (ht_plain_view t) (ht_plain_view t))) /\
  (!t. ht_pgood es t HBoolT ==> ht_fast_infer axs es db {ht_plain_view t} (ht_plain_view t)) /\
  (!x a t b. ht_plain_ok (ht_parity es) a /\ ht_pgood es t b ==>
     ht_fast_infer axs es db {}
       (ht_plain_eq b
         (HVApp (ht_plain_abs (ht_user x) a (ht_plain_view t)) (HVFree (ht_user x) a))
         (ht_plain_view t))) /\
  (!h k l m r a.
     db h (ht_plain_eq a l m) /\ db k (ht_plain_eq a m r)
     ==> ht_fast_infer axs es db (h UNION k) (ht_plain_eq a l r)) /\
  (!h k f g x y a b.
     db h (ht_plain_eq (HFunT a b) f g) /\ db k (ht_plain_eq a x y) ==>
     ht_fast_infer axs es db (h UNION k) (ht_plain_eq b (HVApp f x) (HVApp g y))) /\
  (!h x a b l r.
     db h (ht_plain_eq b l r) /\ ht_plain_ok (ht_parity es) a /\
     (!u. u IN h ==> ~ht_view_free (ht_user x) a u) ==>
     ht_fast_infer axs es db h
       (ht_plain_eq (HFunT a b) (ht_plain_abs (ht_user x) a l) (ht_plain_abs (ht_user x) a r))) /\
  (!h k p q g.
     db h p /\ db k q /\ ((h DELETE q) UNION (k DELETE p)) SUBSET g ==>
     ht_fast_infer axs es db g (ht_plain_eq HBoolT p q)) /\
  (!h p sub. db h p /\ ALL (\q. ht_plain_ok (ht_parity es) (FST q)) sub ==>
     ht_fast_infer axs es db (IMAGE (ht_view_inst sub) h) (ht_view_inst sub p)) /\
  (!h c sub g q.
     db h c /\ ht_plain_replacements (ht_parity es) (ht_psymbol es) sub /\
     ht_fast_premises db h sub g /\ ht_fast_finish db g (ht_view_subst sub c) q ==>
     ht_fast_infer axs es db g q) /\
  (!d p sub.
     MEM d es /\ MEM p (ht_pfacts d) /\
     ht_plain_replacements (ht_parity es) (ht_psymbol es) sub ==>
     ht_fast_infer axs es db {} (ht_view_subst sub p))`;;

let ht_fast_archive = new_definition
 `ht_fast_archive axs es db <=>
     !h p. db h p ==> FINITE h /\ ht_fast_proof axs es h p`;;

let HT_FAST_SUPPLIES = prove
 (`!axs es db g p. ht_fast_archive axs es db /\ ht_fast_supplies db g p
    ==> ht_fast_proof axs es g p`,
  REWRITE_TAC[ht_fast_archive;ht_fast_supplies] THEN MESON_TAC[HT_FAST_WEAKEN]);;

let HT_FAST_BINARY = prove
 (`!axs es db h k p q r.
    ht_fast_archive axs es db /\ db h p /\ db k q /\
    (!u v. ht_pderives axs es u p /\ ht_pderives axs es v q ==>
           ht_pderives axs es (u UNION v) r)
    ==> ht_fast_proof axs es (h UNION k) r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let get tm v = FIRST_ASSUM (fun th ->
    let all = REWRITE_RULE[ht_fast_archive;ht_fast_proof] th in
    let proof = CONJUNCT2 (MATCH_MP all (ASSUME tm)) in
    X_CHOOSE_THEN v STRIP_ASSUME_TAC proof) in
  get `(db:(ht_view_tm->bool)->ht_view_tm->bool) h p` `u:ht_view_tm->bool` THEN
  get `(db:(ht_view_tm->bool)->ht_view_tm->bool) k q` `v:ht_view_tm->bool` THEN
  REWRITE_TAC[ht_fast_proof] THEN EXISTS_TAC `u UNION (v:ht_view_tm->bool)` THEN
  CONJ_TAC THENL [ASM SET_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let HT_FAST_INFER = prove
 (`!axs es db. ht_fast_archive axs es db ==>
      !g q. ht_fast_infer axs es db g q ==> ht_fast_proof axs es g q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ht_fast_archive]) THEN
  MATCH_MP_TAC ht_fast_infer_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[HT_FAST_EMPTY;ht_pderives] THEN MATCH_MP_TAC (ht_plain_rule 0) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[HT_FAST_EMPTY;ht_pderives] THEN MATCH_MP_TAC (ht_plain_rule 1) THEN ASM_MESON_TAC[ht_pgood];
    REWRITE_TAC[ht_fast_proof;ht_pderives] THEN EXISTS_TAC `{ht_plain_view t}` THEN
    REWRITE_TAC[SUBSET_REFL] THEN MATCH_MP_TAC (ht_plain_rule 2) THEN ASM_MESON_TAC[ht_pgood];
    REWRITE_TAC[HT_FAST_EMPTY;ht_pderives] THEN MATCH_MP_TAC (ht_plain_rule 3) THEN ASM_MESON_TAC[ht_pgood];
    MATCH_MP_TAC HT_FAST_BINARY THEN
    MAP_EVERY EXISTS_TAC [`db:(ht_view_tm->bool)->ht_view_tm->bool`;
      `ht_plain_eq a l m`;`ht_plain_eq a m r`] THEN
    ASM_REWRITE_TAC[ht_pderives] THEN MESON_TAC[ht_plain_rule 4];
    MATCH_MP_TAC HT_FAST_BINARY THEN
    MAP_EVERY EXISTS_TAC [`db:(ht_view_tm->bool)->ht_view_tm->bool`;
      `ht_plain_eq (HFunT a b) f g`;`ht_plain_eq a x y`] THEN
    ASM_REWRITE_TAC[ht_pderives] THEN MESON_TAC[ht_plain_rule 5];
    FIRST_ASSUM (fun th ->
      let premise = ASSUME `(db:(ht_view_tm->bool)->ht_view_tm->bool) h (ht_plain_eq b l r)` in
      let pr = CONJUNCT2 (MATCH_MP th premise) in
      X_CHOOSE_THEN `k:ht_view_tm->bool` STRIP_ASSUME_TAC
        (REWRITE_RULE[ht_fast_proof;ht_pderives] pr)) THEN
    REWRITE_TAC[ht_fast_proof;ht_pderives] THEN
    EXISTS_TAC `k:ht_view_tm->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (ht_plain_rule 6) THEN ASM_MESON_TAC[SUBSET];
    MATCH_MP_TAC HT_FAST_WEAKEN THEN EXISTS_TAC `(h DELETE q) UNION (k DELETE (p:ht_view_tm))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_FAST_DED THEN ASM_MESON_TAC[];
    MATCH_MP_TAC HT_FAST_TINST THEN ASM_MESON_TAC[];
    MATCH_MP_TAC HT_FAST_LEM THEN MAP_EVERY EXISTS_TAC
      [`h:ht_view_tm->bool`;`c:ht_view_tm`;`sub:(ht_plain_tm#ht_plain_tm)list`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[];
      ASM_MESON_TAC[ht_fast_premises;HT_FAST_SUPPLIES];
      ASM_MESON_TAC[ht_fast_finish;ht_fast_result;HT_FAST_SUPPLIES]];
    ONCE_REWRITE_TAC[GSYM (ISPEC `ht_view_subst sub` (GEN_ALL (CONJUNCT1 IMAGE_CLAUSES)))] THEN
    MATCH_MP_TAC HT_FAST_INST THEN ASM_REWRITE_TAC[HT_FAST_EMPTY;ht_pderives] THEN
    MATCH_MP_TAC (ht_plain_rule 0) THEN ASM_MESON_TAC[ht_authorized]]);;
