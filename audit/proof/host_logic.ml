(* The logical operations on a domain presented by an encoder. *)
needs "../proof/host_embedding.ml";;

let HT_BOOL_CARRIER = prove
 (`!(u:ht_cosmos). ht_ubool u = ht_carrier (ht_bit u)`,
  REWRITE_TAC[ht_ubool;ht_carrier]);;

let HT_CARRIER_ALL = prove
 (`!(e:B->A) p. (!y. y IN ht_carrier e ==> p y) <=> (!x. p (e x))`,
  REWRITE_TAC[HT_CARRIER] THEN MESON_TAC[]);;

let HT_CARRIER_EXISTS = prove
 (`!(e:B->A) p. (?y. y IN ht_carrier e /\ p y) <=> (?x. p (e x))`,
  REWRITE_TAC[HT_CARRIER] THEN MESON_TAC[]);;

let HT_FMAP_EXT = prove
 (`!(u:ht_cosmos) (e:B->A) (d:C->A) p f.
     ht_universe_ok u /\ ht_emb u e /\
     p IN ht_uspace u (ht_carrier e) (ht_carrier d) /\
     (!x. ht_uapp u p (e x) = d (f x))
     ==> p = ht_fmap u e d f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `ht_ulam (u:ht_cosmos) (ht_carrier (e:B->A)) (\x. ht_uapp u p x)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC HT_ETA_CODE THEN EXISTS_TAC `ht_carrier (d:C->A)` THEN
    ASM_SIMP_TAC[HT_EMB_SMALL];
    MATCH_MP_TAC HT_FMAP_LAMBDA THEN ASM_REWRITE_TAC[]]);;

let ht_emb_simps = [HT_EMB_BOOL;HT_EMB_FMAP;HT_FMAP_APPLY;HT_EMB_SMALL;HT_BIT_EQ;
                    HT_CARRIER_IN;HT_FMAP_SPACE;HT_BOOL_CARRIER];;

let ht_bool_lift_tac body =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC (body::ht_emb_simps) THEN
  REPEAT (MATCH_MP_TAC HT_FMAP_LAMBDA THEN ASM_SIMP_TAC ht_emb_simps THEN
          TRY GEN_TAC);;

let HT_LIFT_EQ = prove
 (`!(u:ht_cosmos) (e:B->A). ht_universe_ok u /\ ht_emb u e ==>
     ht_uequal u (ht_carrier e) =
     ht_fmap u e (ht_fmap u e (ht_bit u)) (=)`,
  ht_bool_lift_tac ht_uequal THEN ASM_MESON_TAC[ht_emb]);;

let HT_LIFT_AND = prove
 (`!(u:ht_cosmos). ht_universe_ok u ==>
     ht_uand u = ht_fmap u (ht_bit u) (ht_fmap u (ht_bit u) (ht_bit u)) (/\)`,
  ht_bool_lift_tac ht_uand THEN SIMP_TAC[]);;

let HT_LIFT_IMP = prove
 (`!(u:ht_cosmos). ht_universe_ok u ==>
     ht_uimp u = ht_fmap u (ht_bit u) (ht_fmap u (ht_bit u) (ht_bit u)) (==>)`,
  ht_bool_lift_tac ht_uimp THEN SIMP_TAC[]);;

let HT_LIFT_NOT = prove
 (`!(u:ht_cosmos). ht_universe_ok u ==>
     ht_unot u = ht_fmap u (ht_bit u) (ht_bit u) (~)`,
  ht_bool_lift_tac ht_unot THEN SIMP_TAC[]);;

let HT_LIFT_ALL = prove
 (`!(u:ht_cosmos) (e:B->A). ht_universe_ok u /\ ht_emb u e ==>
     ht_uall u (ht_carrier e) =
       ht_fmap u (ht_fmap u e (ht_bit u)) (ht_bit u) (!)`,
  ht_bool_lift_tac ht_uall THEN
  ASM_SIMP_TAC (ETA_AX::HT_CARRIER_ALL::ht_emb_simps));;

let HT_LIFT_EXISTS = prove
 (`!(u:ht_cosmos) (e:B->A). ht_universe_ok u /\ ht_emb u e ==>
     ht_uexists u (ht_carrier e) =
       ht_fmap u (ht_fmap u e (ht_bit u)) (ht_bit u) (?)`,
  ht_bool_lift_tac ht_uexists THEN
  ASM_SIMP_TAC (ETA_AX::HT_CARRIER_EXISTS::ht_emb_simps));;

let ht_host_choice = new_definition
 `ht_host_choice (u:ht_cosmos) (e:B->A) p =
    ht_invcode e (ht_uapp u (ht_uselect u (ht_carrier e)) (ht_fmap u e (ht_bit u) p))`;;

let HT_LIFT_CHOICE = prove
 (`!(u:ht_cosmos) (e:B->A). ht_universe_ok u /\ ht_emb u e ==>
     ht_uselect u (ht_carrier e) =
       ht_fmap u (ht_fmap u e (ht_bit u)) e (ht_host_choice u e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`ht_carrier (e:B->A)`] HT_USELECT_IN) THEN
  ASM_SIMP_TAC[HT_EMB_SMALL;HT_BOOL_CARRIER;HT_FMAP_SPACE] THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_FMAP_EXT THEN ASM_SIMP_TAC ht_emb_simps THEN
  GEN_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[ht_host_choice] THEN
  MATCH_MP_TAC HT_INV_CODE THEN MATCH_MP_TAC HT_UAPP_IN THEN
  EXISTS_TAC `ht_carrier (ht_fmap (u:ht_cosmos) (e:B->A) (ht_bit u))` THEN
  ASM_SIMP_TAC ht_emb_simps);;

let HT_HOST_CHOICE = prove
 (`!(u:ht_cosmos) (e:B->A) p.
     ht_universe_ok u /\ ht_emb u e /\ (?x. p x) ==> p (ht_host_choice u e p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`ht_carrier (e:B->A)`;
                 `ht_fmap (u:ht_cosmos) (e:B->A) (ht_bit u) p`] HT_CHOICE_CODE) THEN
  ASM_SIMP_TAC (HT_LIFT_CHOICE::HT_CARRIER_EXISTS::ht_emb_simps) THEN ASM_MESON_TAC[]);;
