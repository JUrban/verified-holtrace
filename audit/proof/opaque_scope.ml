(* The wire format resolves both halves of a substitution from the
   current term array. No recursive scope scan is needed at use sites. *)
needs "../proof/opaque_archive.ml";;

let HT_SELECTED_IDS = prove
 (`!P (tms:A list) ids args rest.
    ALL P tms /\ ht_indices (LENGTH tms) ids args rest ==>
    ALL P (MAP (\i. EL i tms) ids)`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2
    (ASSUME_TAC o REWRITE_RULE[GSYM ALL_EL]) (MP_TAC o CONJUNCT1 o MATCH_MP HT_INDICES)) THEN
  REWRITE_TAC[ALL_MAP;o_DEF;GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let HT_SELECTED_CLAIM = prove
 (`!P tms line h p.
    ALL P tms /\ ht_read_claim tms line = SOME(h,p)
    ==> ALL P (CONS p h)`,
  REWRITE_TAC[HT_READ_CLAIM;ht_claim] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> MP_TAC(MATCH_MP HT_SELECTED_IDS (CONJ h th)))) THEN
  ASM_REWRITE_TAC[ALL_APPEND;ALL] THEN MESON_TAC[]);;

let HT_SELECTED_PAIRS = prove
 (`!P (tms:A list) pairs args.
    ALL P tms /\ ht_pairs tms pairs args ==>
    ALL P (APPEND (MAP FST pairs) (MAP SND pairs))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_pairs;MAP;ALL_APPEND;ALL] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> MP_TAC(MATCH_MP HT_SELECTED_IDS (CONJ h th)))) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ALL_APPEND]) THEN
  ASM_REWRITE_TAC[MAP;ALL] THEN ASM_MESON_TAC[]);;

let HT_SELECTED_RULE = prove
 (`!P tys tms n line r.
    ALL P tms /\ ht_read_inference tys tms n line = SOME r
    ==> ALL P (ht_arguments r)`,
  REWRITE_TAC[HT_READ_INFERENCE;ht_inference] THEN REPEAT GEN_TAC THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ht_arguments;ALL] THEN
  TRY (MATCH_MP_TAC HT_SELECTED_PAIRS THEN ASM_MESON_TAC[]) THEN
  TRY (FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> MP_TAC(MATCH_MP HT_SELECTED_IDS (CONJ h th)))) THEN
       REWRITE_TAC[MAP;ALL]) THEN
  FIRST_ASSUM (MP_TAC o CONJUNCT1 o MATCH_MP HT_INDEX) THEN
  ASM_MESON_TAC[ALL_EL]);;

let ht_scope_specialize th = GEN `env:(string#term)list` (ISPEC `ht_in_scope env` th);;
let HT_SCOPE_IDS = ht_scope_specialize HT_SELECTED_IDS;;
let HT_SCOPE_PAIRS = ht_scope_specialize HT_SELECTED_PAIRS;;
let HT_SCOPE_CLAIM = ht_scope_specialize HT_SELECTED_CLAIM;;
let HT_SCOPE_RULE = ht_scope_specialize HT_SELECTED_RULE;;
