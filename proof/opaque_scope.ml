(* The wire format resolves both halves of a substitution from the
   current term array. No recursive scope scan is needed at use sites. *)
needs "../proof/opaque_archive.ml";;

let HT_SCOPE_IDS = prove
 (`!env tms ids args rest.
    ALL (ht_in_scope env) tms /\ ht_indices (LENGTH tms) ids args rest ==>
    ALL (ht_in_scope env) (MAP (\i. EL i tms) ids)`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2
    (ASSUME_TAC o REWRITE_RULE[GSYM ALL_EL]) (MP_TAC o CONJUNCT1 o MATCH_MP HT_INDICES)) THEN
  REWRITE_TAC[ALL_MAP;o_DEF;GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let HT_SCOPE_CLAIM = prove
 (`!env tms line h p.
    ALL (ht_in_scope env) tms /\ ht_read_claim tms line = SOME(h,p)
    ==> ALL (ht_in_scope env) (CONS p h)`,
  REWRITE_TAC[HT_READ_CLAIM;ht_claim] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> MP_TAC(MATCH_MP HT_SCOPE_IDS (CONJ h th)))) THEN
  ASM_REWRITE_TAC[ALL_APPEND;ALL] THEN MESON_TAC[]);;

let HT_SCOPE_PAIRS = prove
 (`!env tms pairs args.
    ALL (ht_in_scope env) tms /\ ht_pairs tms pairs args ==>
    ALL (ht_in_scope env) (APPEND (MAP FST pairs) (MAP SND pairs))`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_pairs;MAP;ALL_APPEND;ALL] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> MP_TAC(MATCH_MP HT_SCOPE_IDS (CONJ h th)))) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ALL_APPEND]) THEN
  ASM_REWRITE_TAC[MAP;ALL] THEN ASM_MESON_TAC[]);;

let HT_SCOPE_RULE = prove
 (`!env tys tms n line r.
    ALL (ht_in_scope env) tms /\ ht_read_inference tys tms n line = SOME r
    ==> ALL (ht_in_scope env) (ht_arguments r)`,
  REWRITE_TAC[HT_READ_INFERENCE;ht_inference] THEN REPEAT GEN_TAC THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ht_arguments;ALL] THEN
  TRY (MATCH_MP_TAC HT_SCOPE_PAIRS THEN ASM_MESON_TAC[]) THEN
  TRY (FIRST_ASSUM (fun th -> FIRST_ASSUM (fun h -> MP_TAC(MATCH_MP HT_SCOPE_IDS (CONJ h th)))) THEN
       REWRITE_TAC[MAP;ALL]) THEN
  FIRST_ASSUM (MP_TAC o CONJUNCT1 o MATCH_MP HT_INDEX) THEN
  ASM_MESON_TAC[ALL_EL]);;
