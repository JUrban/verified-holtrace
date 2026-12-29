(* Interface to the already checked single-file image. This conditional
   corollary uses the full-check postcondition, with the three standard
   axioms, on precisely the bytes scanned for the link. The image by
   itself does not check this link. *)
needs "../proof/two_files.ml";;
needs "../proof/proof_index.ml";;

let ht_image_link = new_definition
 `ht_image_link gs bs =
    ht_bind (ht_read_spec gs) (\g.
    ht_bind (ht_proof_index bs) (\r.
      if ht_confirm (FST g) (SND g) (FST r) (ht_exports (SND r))
      then SOME(LENGTH(SND g)) else NONE))`;;

let HT_IMAGE_LINK = prove
 (`!gs bs ds h q n.
    ht_full_check ht_flt_policy bs = SOME(ds,h,q) /\ ht_image_link gs bs = SOME n ==>
    ?src. ht_same_language gs n src ds /\
          ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
          (!p. ht_nonstandard gs p ==>
               ht_in_language (ht_shared src ds) p /\
               ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                           (MAP ht_translate ds) {} (ht_to_view p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP HT_PROOF_INDEX th) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP HT_FULL_SOUND th))) MP_TAC) THEN
  ASM_REWRITE_TAC[ht_image_link] THEN
  REWRITE_TAC[HT_BIND;EXISTS_PAIR_THM;ht_bind;HT_OPTION_GUARD;option_INJ;FST;SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `src:ht_entry list`
    (X_CHOOSE_THEN `qs:term list` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `src:ht_entry list` THEN SUBST1_TAC (SYM (ASSUME `LENGTH (qs:term list) = n`)) THEN
  MATCH_MP_TAC HT_CONFIRM THEN EXISTS_TAC `ht_exports db` THEN
  ASM_REWRITE_TAC[ht_cut_context] THEN ASM_MESON_TAC[HT_EXPORTS_PROVED;ht_cut_proved]);;
