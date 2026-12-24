(* Read preservation outside the exact may-write lists of the wrappers. *)
needs "../outer-proof/stores.ml";;

let ht_protected = new_definition
 `ht_protected writes s t <=>
    !a n. ALL (nonoverlapping (a,n)) writes ==>
          read (memory :> bytes(a,n)) t = read (memory :> bytes(a,n)) s`;;

let ht_same_words = new_definition
 `ht_same_words (a,n) s t <=>
    !i. i + 8 <= n ==>
        read (memory :> bytes64 (word_add a (word i))) t =
        read (memory :> bytes64 (word_add a (word i))) s`;;

let HT_PROTECT_SUB = prove
 (`!writes:(int64#num)list. !a n i.
     ALL (nonoverlapping (a,n)) writes /\ i+8 <= n ==>
     ALL (nonoverlapping (word_add a (word i),8)) writes`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRUCT_CASES_TAC (ISPEC `h:int64#num` (cases "prod")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [NONOVERLAPPING_TAC; ASM_MESON_TAC[]]);;

let HT_PROTECTED_WORDS = prove
 (`!writes s t a n. ht_protected writes s t /\ ALL (nonoverlapping (a,n)) writes ==>
    ht_same_words (a,n) s t`,
  REWRITE_TAC[ht_protected;ht_same_words] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`word_add a (word i):int64`;`8`]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HT_PROTECT_SUB THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[bytes64;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]]);;

let HT_PROTECTED_INPUT = prove
 (`!writes s t a bs. ht_protected writes s t /\ ALL (nonoverlapping (a,LENGTH bs)) writes /\
     ht_input s a bs ==> ht_input t a bs`,
  REWRITE_TAC[ht_protected;ht_input;bytelist;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_PROTECT_TAC =
  REWRITE_TAC[ht_protected;ALL;SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT STRIP_TAC THEN
  W(fun (asl,_) ->
    let ths = map snd asl in
    CONV_TAC(LAND_CONV(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
      (NONOVERLAPPING_DRIVERS ths,FILTER_CANONIZE_ASSUMPTIONS ths)))) THEN REFL_TAC;;

let ht_wrap_protection th writes =
  let frame = rand(snd(dest_imp(concl(SPEC_ALL th)))) in
  let statement = vsubst [frame,`frame:x86state->x86state->bool`;
      writes,`writes:(int64#num)list`]
     `!s t. frame s t ==> ht_protected writes s t` in
  GEN_ALL(prove(statement,HT_PROTECT_TAC));;

let HT_WRAPB_PROTECTED = ht_wrap_protection HT_WRAPB
 `[(word_sub stack (word 144):int64,144);
   (base,16*cap);(tbl,8*(2 EXP 28));(slots,8*limit);
   (word_add ctx (word 40),8);(word_add ctx (word 104),8)]`;;

let HT_WRAPA_PROTECTED = ht_wrap_protection HT_WRAPA
 `[(word_sub stack (word 104):int64,104);
   (nb,16*nc);(nh,8*(2 EXP 28));(base,16*cap);(tbl,8*(2 EXP 28));(slots,8*limit);
   (word_add ctx (word 8),8);(word_add ctx (word 40),8);(word_add ctx (word 104),8)]`;;

let ht_term_writes =
 `[(word_sub stack (word 216):int64,216);
   (base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots);
   (word_add ctx (word 72),8);(word_add ctx (word 128),8)]`;;

let HT_WRAPC_PROTECTED = ht_wrap_protection HT_WRAPC ht_term_writes;;
let HT_WRAPE_PROTECTED = ht_wrap_protection HT_WRAPE ht_term_writes;;
let HT_WRAPF_PROTECTED = ht_wrap_protection HT_WRAPF ht_term_writes;;

let HT_WRAPD_PROTECTED = ht_wrap_protection HT_WRAPD
 `[(word_sub stack (word 144):int64,144);
   (nb,16*nc);(nh,8*(2 EXP 28));(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots);
   (word_add ctx (word 8),8);(word_add ctx (word 72),8);(word_add ctx (word 128),8)]`;;

let HT_DRIVE_PROTECTED = prove
 (`!stack s t. ht_drive_frame stack s t ==>
       ht_protected [(word_sub stack (word 16),16)] s t`,
  REWRITE_TAC[ht_drive_frame] THEN HT_PROTECT_TAC);;

let HT_INIT_PROTECTED = prove
 (`!stack s t. ht_drive_init_frame stack s t ==>
       ht_protected [(word_sub stack (word 32),32)] s t`,
  REWRITE_TAC[ht_drive_init_frame] THEN HT_PROTECT_TAC);;
