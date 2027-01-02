(* The theory grows in proof order. The proof of a subset witness is in
   the archive before its own type or either bijection function exists. *)
needs "../proof/fast_lemma.ml";;

let HT_FAST_TYPE_MORE = prove
 (`!es d t. ht_plain_ok (ht_parity es) t ==> ht_plain_ok (ht_parity (CONS d es)) t`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_plain_ok_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[ht_plain_ok_RULES] THEN
  STRIP_TAC THEN MATCH_MP_TAC (el 3 (CONJUNCTS (SPEC_ALL ht_plain_ok_RULES))
      |> GEN_ALL) THEN ASM_REWRITE_TAC[ht_parity;ht_pops;MAP_APPEND;MEM_APPEND] THEN
  ASM_MESON_TAC[ht_parity]);;

let HT_FAST_SCHEME_MORE = prove
 (`!es d a b. ht_plain_instance (ht_parity es) a b ==>
             ht_plain_instance (ht_parity (CONS d es)) a b`,
  REWRITE_TAC[ht_plain_instance] THEN MESON_TAC[HT_FAST_TYPE_MORE]);;

let HT_FAST_LANGUAGE_MORE = prove
 (`!es d t. ht_plain_language (ht_parity es) (ht_psymbol es) t ==>
           ht_plain_language (ht_parity (CONS d es)) (ht_psymbol (CONS d es)) t`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_plain_tm_INDUCT THEN
  REWRITE_TAC[ht_plain_language;ht_psymbol;ht_psyms;MEM_APPEND] THEN
  REPEAT CONJ_TAC THEN MESON_TAC[HT_FAST_TYPE_MORE;HT_FAST_SCHEME_MORE]);;

let HT_FAST_GOOD_MORE = prove
 (`!es d t a. ht_pgood es t a ==> ht_pgood (CONS d es) t a`,
  REWRITE_TAC[ht_pgood;ht_plain_good] THEN MESON_TAC[HT_FAST_LANGUAGE_MORE]);;

let HT_FAST_AUTH_MORE = prove
 (`!axs es d p. ht_authorized axs es p ==> ht_authorized axs (CONS d es) p`,
  REWRITE_TAC[ht_authorized;MEM] THEN MESON_TAC[REWRITE_RULE[ht_pgood] HT_FAST_GOOD_MORE]);;

let HT_FAST_REPLACE_MORE = prove
 (`!es d sub. ht_plain_replacements (ht_parity es) (ht_psymbol es) sub ==>
    ht_plain_replacements (ht_parity (CONS d es)) (ht_psymbol (CONS d es)) sub`,
  REWRITE_TAC[ht_plain_replacements] THEN MESON_TAC[REWRITE_RULE[ht_pgood] HT_FAST_GOOD_MORE]);;

let HT_FAST_DERIVES_MORE = prove
 (`!axs es d h p. ht_pderives axs es h p ==> ht_pderives axs (CONS d es) h p`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[ht_pderives] THEN
  MATCH_MP_TAC ht_plain_derives_INDUCT THEN
  let good = REWRITE_RULE[ht_pgood] HT_FAST_GOOD_MORE in
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC (ht_plain_rule 0) THEN ASM_MESON_TAC[HT_FAST_AUTH_MORE];
    MATCH_MP_TAC (ht_plain_rule 1) THEN ASM_MESON_TAC[good];
    MATCH_MP_TAC (ht_plain_rule 2) THEN ASM_MESON_TAC[good];
    MATCH_MP_TAC (ht_plain_rule 3) THEN ASM_MESON_TAC[good;HT_FAST_TYPE_MORE];
    MATCH_MP_TAC (ht_plain_rule 4) THEN EXISTS_TAC `m:ht_view_tm` THEN ASM_MESON_TAC[];
    MATCH_MP_TAC (ht_plain_rule 5) THEN EXISTS_TAC `a:ht_plain_type` THEN ASM_MESON_TAC[];
    MATCH_MP_TAC (ht_plain_rule 6) THEN ASM_MESON_TAC[HT_FAST_TYPE_MORE];
    MATCH_MP_TAC (ht_plain_rule 7) THEN EXISTS_TAC `l:ht_view_tm` THEN ASM_MESON_TAC[];
    MATCH_MP_TAC (ht_plain_rule 8) THEN ASM_MESON_TAC[];
    MATCH_MP_TAC (ht_plain_rule 9) THEN ASM_MESON_TAC[HT_FAST_REPLACE_MORE];
    MATCH_MP_TAC (ht_plain_rule 10) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[GSYM ALL_MEM]) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[HT_FAST_TYPE_MORE]]);;

let HT_FAST_MORE = prove
 (`!axs es d h p. ht_fast_proof axs es h p ==> ht_fast_proof axs (CONS d es) h p`,
  REWRITE_TAC[ht_fast_proof] THEN MESON_TAC[HT_FAST_DERIVES_MORE]);;
