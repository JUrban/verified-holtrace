(* base is RSP at either callee. The two walks and their return
   addresses can overwrite the same 3145736 bytes. The next 40 bytes
   store the arguments, saved R12 and caller's return address. *)
needs "../../proof/acover_code.ml";;

let ht_ac_frame = new_definition
 `ht_ac_frame base n s t <=>
    read RBX t = read RBX s /\ read R13 t = read R13 s /\
    ht_protected [(ht_visit_area base,n)] s t`;;

let HT_AC_TRANS = prove
 (`!base n s t u. ht_ac_frame base n s t /\ ht_ac_frame base n t u ==>
    ht_ac_frame base n s u`,
  REWRITE_TAC[ht_ac_frame;ht_protected] THEN MESON_TAC[]);;

let HT_AC_WIDEN = prove
 (`!base s t. ht_ac_frame base 3145736 s t ==> ht_ac_frame base 3145768 s t`,
  REWRITE_TAC[ht_ac_frame;ht_protected;ht_visit_area;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC);;

let HT_AC_OPEN_FRAME = prove
 (`!base s t. ht_ac_open base s t ==> ht_ac_frame base 3145768 s t`,
  REWRITE_TAC[ht_ac_open;ht_ac_frame;ht_visit_area] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_AC_CALL_FRAME = prove
 (`!base s t. ht_ac_call base s t ==> ht_ac_frame base 3145736 s t`,
  REWRITE_TAC[ht_ac_call;ht_ac_frame;ht_visit_area] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_AC_VISIT_FRAME = prove
 (`!base s t. ht_visit_post base s t ==>
    ht_ac_frame base 3145736 s t /\ read R12 t = read R12 s`,
  REWRITE_TAC[ht_ac_frame;ht_visit_post;ht_claim_regs;ht_protected;ht_visit_area;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC);;

let HT_AC_JUMP_FRAME = prove
 (`!base s t. ht_ac_jump s t ==>
    ht_ac_frame base 3145736 s t /\ read R12 t = read R12 s /\
    read RSP t = read RSP s /\ read RAX t = read RAX s`,
  REWRITE_TAC[ht_ac_jump;ht_ac_frame] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_AC_FINISH_FRAME = prove
 (`!base s t. ht_ac_finish s t ==> ht_ac_frame base 3145768 s t`,
  REWRITE_TAC[ht_ac_finish;ht_ac_frame] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_AC_SAVED_FOOTPRINT = prove
 (`!base tb mb tm len ra.
    ht_footprint [(word_add base (word 8),40)] (ht_ac_saved base tb mb tm len ra)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_footprint;ht_ac_saved] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`[(word_add base (word 8):int64,40)]`;`word_add base (word 8):int64`;`40`;
                `s:x86state`;`t:x86state`] HT_AGREE_WORDS) THEN
  ASM_REWRITE_TAC[MEM;ht_same_words] THEN
  DISCH_THEN(fun h -> MAP_EVERY (fun i ->
    ASSUME_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH;WORD_ADD_0]
      (SPEC (mk_small_numeral i) h))) [0;8;16;24;32]) THEN ASM_REWRITE_TAC[]);;

let ht_ac_site = new_definition
 `ht_ac_site pc base nb tb mb names types nodes s <=>
    nonoverlapping (word pc,659) (ht_visit_area base,3145768) /\
    !t. ht_protected [(ht_visit_area base,3145768)] s t ==>
       bytes_loaded t (word pc) ht_acover_mc /\ ht_goal_graph nb tb mb names types nodes t`;;

let HT_AC_READ = prove
 (`!pc base nb tb mb names types nodes s.
    ht_ac_site pc base nb tb mb names types nodes s ==>
    bytes_loaded s (word pc) ht_acover_mc /\ ht_goal_graph nb tb mb names types nodes s /\
    nonoverlapping (word pc,659) (base,40) /\ nonoverlapping (word pc,659) (base,8)`,
  REWRITE_TAC[ht_ac_site;ht_visit_area;ht_protected] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `s:x86state`) THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_AC_ADVANCE = prove
 (`!pc base nb tb mb names types nodes s t.
    ht_ac_site pc base nb tb mb names types nodes s /\ ht_ac_frame base 3145768 s t ==>
    ht_ac_site pc base nb tb mb names types nodes t`,
  REWRITE_TAC[ht_ac_site;ht_ac_frame] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN ASM_MESON_TAC[]);;

let ht_ac_live = new_definition
 `ht_ac_live pc base nb tb mb names types nodes tm len ra s <=>
    ht_ac_site pc base nb tb mb names types nodes s /\ ht_ac_saved base tb mb tm len ra s`;;

let HT_AC_LIVE = prove
 (`!pc base nb tb mb names types nodes tm len ra s t.
    ht_ac_live pc base nb tb mb names types nodes tm len ra s /\ ht_ac_frame base 3145736 s t ==>
    ht_ac_live pc base nb tb mb names types nodes tm len ra t`,
  REWRITE_TAC[ht_ac_live] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_AC_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_SIMP_TAC[HT_AC_WIDEN];
    MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
      [`[(word_add base (word 8):int64,40)]`;`[(ht_visit_area base,3145736)]`;`s:x86state`] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ac_frame]) THEN
    ASM_REWRITE_TAC[HT_AC_SAVED_FOOTPRINT;ALLPAIRS;ALL] THEN REWRITE_TAC[ht_visit_area] THEN
    NONOVERLAPPING_TAC]);;

let HT_AC_CALLEES = prove
 (`!pc base nb tb mb names types nodes s.
    ht_ac_site pc base nb tb mb names types nodes s ==>
    ht_mn_site (pc+89) base nb tb mb names types nodes s /\
    ht_seal_site (pc+242) base nb tb mb names types nodes s`,
  REWRITE_TAC[ht_ac_site;ht_mn_site;ht_seal_site;ht_visit_area] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY (NONOVERLAPPING_TAC THEN NO_TAC) THEN
  X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `t:x86state`) THEN (ANTS_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;ALL]) THEN REWRITE_TAC[ht_protected;ALL] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC;
    STRIP_TAC THEN ASM_SIMP_TAC[HT_AC_MN_BYTES;HT_AC_SEAL_BYTES]]));;

let HT_AC_SPINE = prove
 (`!names types vs w.
    ht_tykey names types w (ht_tyargs (MAP Tyvar vs)) ==>
    (ival w < &0 <=> ~(vs = [])) /\
    (!v rest. vs = CONS v rest ==>
     types (val(ht_hi31 w)) (Tyvar v) /\ types (val(ht_lo31 w)) (ht_tyargs (MAP Tyvar rest)))`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `vs:string list` list_CASES) THEN
  REWRITE_TAC[ht_tyargs;MAP] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_tyshape] o MATCH_MP HT_TM_TYFIELDS) THEN
  ASM_REWRITE_TAC[HT_MN_TAG;ARITH;NOT_CONS_NIL;CONS_11] THEN ASM_MESON_TAC[]);;

let ht_ac_params =
 [`pc:num`;`base:int64`;`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
  `types:num->type->bool`;`nodes:num->term->bool`];;

let ht_ac_args = ht_ac_params @ [`tm:int64`;`len:int64`;`ra:int64`];;

let ht_ac_restore s t =
  MP_TAC(SPECL (ht_ac_args @ [s;t]) HT_AC_LIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC];;

let ht_ac_facts st =
  let h = REWRITE_RULE[ht_ac_live] (ASSUME(list_mk_comb(`ht_ac_live`,ht_ac_args @ [st]))) in
  let site = CONJUNCT1 h in
  STRIP_ASSUME_TAC h THEN STRIP_ASSUME_TAC (REWRITE_RULE[ht_ac_saved] (CONJUNCT2 h)) THEN
  STRIP_ASSUME_TAC (MATCH_MP HT_AC_READ site) THEN STRIP_ASSUME_TAC (MATCH_MP HT_AC_CALLEES site);;
