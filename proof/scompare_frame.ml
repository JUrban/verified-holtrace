(* The comparison and both scans reuse nested parts of one scratch
   area. They preserve the same five arguments and the driver state. *)
needs "../../proof/scompare.ml";;

let ht_sc_area = new_definition
 `ht_sc_area stack n = (word_sub stack (word n):int64,n)`;;

let ht_sc_post = new_definition
 `ht_sc_post stack n s t <=>
    ht_sm_args_keep s t /\ ht_protected [ht_sc_area stack n] s t`;;

let ht_sc_args = new_definition
 `ht_sc_args ctx base masks named p il s <=>
    read RBX s = ctx /\ read RDI s = base /\ read RSI s = masks /\ read RDX s = p /\
    read RCX s = word(LENGTH il) /\ read R8 s = word_zx (ht_smask (ht_named_id named) il)`;;

let HT_SC_ARGS = prove
 (`!stack n s t ctx base masks named p il.
    ht_sc_post stack n s t /\ ht_sc_args ctx base masks named p il s ==>
    ht_sc_args ctx base masks named p il t`,
  REWRITE_TAC[ht_sc_post;ht_sm_args_keep;ht_claim_regs;ht_sc_args] THEN MESON_TAC[]);;

let HT_SC_JOIN = prove
 (`!stack n s t u. ht_sc_post stack n s t /\ ht_sc_post stack n t u ==>
                    ht_sc_post stack n s u`,
  REWRITE_TAC[ht_sc_post;ht_sm_args_keep;ht_claim_regs;ht_protected] THEN MESON_TAC[]);;

let HT_SC_GROW = prove
 (`!stack n i m s t. i+m <= n /\
      ht_sc_post (word_sub stack (word i)) m s t ==> ht_sc_post stack n s t`,
  REWRITE_TAC[ht_sc_post;ht_sc_area;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC);;

let HT_SC_RO = prove
 (`!stack n s t. ht_sm_args_keep s t /\ read memory t = read memory s ==> ht_sc_post stack n s t`,
  REWRITE_TAC[ht_sc_post;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_SC_RA = prove
 (`!stack n s t. n+8 <= 2 EXP 64 /\ ht_sc_post stack n s t ==>
    read (memory :> bytes64 stack) t = read (memory :> bytes64 stack) s`,
  REWRITE_TAC[ht_sc_post;ht_sc_area;ht_protected;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`stack:int64`;`8`]) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;REWRITE_TAC[bytes64;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]]);;

let HT_SC_PUSH_KEEP = prove
 (`!stack s t. ht_sc_push_frame stack s t ==> ht_sc_post stack 49208 s t`,
  REWRITE_TAC[ht_sc_push_frame;ht_sm_args_keep;ht_claim_regs;ht_sc_post;ht_sc_area] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN POP_ASSUM MP_TAC THENL
   [HT_READ_FRAME_TAC;HT_PROTECT_TAC]);;

let HT_SC_CALL_KEEP = prove
 (`!stack s t. ht_sc_call_frame stack s t ==> ht_sc_post stack 49208 s t /\
    read R9 t = read R9 s /\ read R10 t = read R10 s`,
  REWRITE_TAC[ht_sc_call_frame;ht_sm_args_keep;ht_claim_regs;ht_sc_post;ht_sc_area] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [CONJ_TAC THEN POP_ASSUM MP_TAC THENL [HT_READ_FRAME_TAC;HT_PROTECT_TAC];
    POP_ASSUM MP_TAC THEN HT_READ_FRAME_TAC]);;

let HT_SC_READ_KEEP = prove
 (`!s t. ht_sc_read_frame s t ==>
     ht_sm_args_keep s t /\ read memory t = read memory s /\ read RSP t = read RSP s`,
  REWRITE_TAC[ht_sc_read_frame;ht_sm_args_keep;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_SC_POP_KEEP = prove
 (`!s t. ht_sc_pop_frame s t ==> ht_sm_args_keep s t /\ read memory t = read memory s`,
  REWRITE_TAC[ht_sc_pop_frame;ht_sm_args_keep;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_SC_CALL_LOW = prove
 (`!stack s t. ht_sc_call_frame stack s t ==>
    ht_sc_post (word_sub stack (word 48)) 49160 s t`,
  REWRITE_TAC[ht_sc_call_frame;ht_sm_args_keep;ht_claim_regs;ht_sc_post;ht_sc_area] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN POP_ASSUM MP_TAC THENL
   [HT_READ_FRAME_TAC;HT_PROTECT_TAC]);;

let HT_SC_RETURN_LOW = prove
 (`!stack s t. ht_sm_post (word_sub stack (word 56)) s t ==>
     ht_sc_post (word_sub stack (word 48)) 49160 s t`,
  REWRITE_TAC[ht_sm_post;ht_visit_post;ht_visit_area;ht_sc_post;ht_sc_area;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC);;

let HT_SC_SAVED = prove
 (`!stack a b x y start rev s t.
    ht_sc_saved stack a b x y start rev s /\
    ht_sc_post (word_sub stack (word 48)) 49160 s t ==>
    ht_sc_saved stack a b x y start rev t`,
  REWRITE_TAC[ht_sc_post;ht_sc_area;ht_protected;ALL;ht_sc_saved] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  W(fun (_,g) -> FIRST_X_ASSUM (MP_TAC o SPECL [rand(rand(rand(rator(lhand g))));`8`])) THEN
  (ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC]) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes64;READ_COMPONENT_COMPOSE]) THEN
  ASM_SIMP_TAC[bytes64;READ_COMPONENT_COMPOSE]);;

let ht_sc_codes = new_definition
 `ht_sc_codes pc ctx slots cache base masks nodes named types p il s <=>
    bytes_loaded s (word pc) ht_scompare_mc /\
    read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
    read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\
    ht_sm_reads (pc+77) base masks nodes named types p il s`;;

let ht_sc_site = new_definition
 `ht_sc_site pc stack ctx slots cache base masks nodes named types p il s <=>
    nonoverlapping (word pc,331) (ht_sc_area stack 49208) /\
    ht_codes nodes /\ ht_codes types /\ LENGTH il < 2 EXP 64 /\
    !t. ht_protected [ht_sc_area stack 49208] s t ==>
      ht_sc_codes pc ctx slots cache base masks nodes named types p il t`;;

let HT_SC_CODES = prove
 (`!pc stack ctx slots cache base masks nodes named types p il s t.
    ht_sc_site pc stack ctx slots cache base masks nodes named types p il s /\
    ht_sc_post stack 49208 s t ==>
    ht_sc_codes pc ctx slots cache base masks nodes named types p il t`,
  REWRITE_TAC[ht_sc_site;ht_sc_post] THEN MESON_TAC[]);;

let HT_SC_INNER = prove
 (`!pc stack ctx slots cache base masks nodes named types p il s t.
    ht_sc_site pc stack ctx slots cache base masks nodes named types p il s /\
    ht_sc_post stack 49208 s t ==>
    ht_sm_site (pc+77) base masks nodes named types p il
       (ht_visit_area (word_sub stack (word 56))) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sc_site;ht_sc_post;ht_sm_site;ht_sc_area;
    ht_visit_area;ht_protected;ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `u:x86state` th)) THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `read (memory :> bytes(a,n)) t` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN NONOVERLAPPING_TAC;
    SIMP_TAC[ht_sc_codes]]);;

let HT_SC_REFL = prove
 (`!stack n s. ht_sc_post stack n s s`,
  REWRITE_TAC[ht_sc_post;ht_sm_args_keep;ht_claim_regs;ht_protected]);;
