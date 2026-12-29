(* A common tail for the private arrows of a new type and the two
   schemes of its abstraction and representation constants. *)
needs "../outer-proof/tychain.ml";;

let ht_tyfun_mc = define_assert_from_elf "ht_tyfun_mc" "../tyfun.o"
 ([0x48;0xc1;0xe1;0x1f;0x48;0x01;0xc1;0x48;0xb8;0x00;0x00;0x00;
   0x00;0x00;0x00;0x00;0x80;0x48;0x01;0xc1]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tybuild_mc))));;

let HT_TYFUN_EXEC = X86_MK_EXEC_RULE ht_tyfun_mc;;
let HT_TYFUN_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_tyfun_mc ht_tybuild_mc 20;;

let HT_TYFUN_KEY = prove
 (`!prior old layout us vs s i x j y.
    ht_space layout /\ ht_known prior old layout us vs s /\ prior i x /\ prior j y ==>
    ht_tykey (\i x. F) prior (ht_pack 2 i j) (Fun x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_tykey] THEN
  MAP_EVERY EXISTS_TAC [`2`;`i:num`;`j:num`] THEN
  ASM_REWRITE_TAC[ht_tyshape;ARITH_RULE `2 < 4`] THEN
  CONJ_TAC THEN MATCH_MP_TAC HT_CHN_BOUND THENL
   [MAP_EVERY EXISTS_TAC [ht_chn_layout;`prior:num->type->bool`;`old:num->term->bool`;
      `us:type list`;`vs:term list`;`s:x86state`;`x:type`];
    MAP_EVERY EXISTS_TAC [ht_chn_layout;`prior:num->type->bool`;`old:num->term->bool`;
      `us:type list`;`vs:term list`;`s:x86state`;`y:type`]] THEN ASM_REWRITE_TAC[]);;

let ht_tf_step = new_definition
 `ht_tf_step = MAYCHANGE [RIP;RAX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_TF_STEP = prove
 (`!pc stack i j. ensures x86
     (\s. bytes_loaded s (word pc) ht_tyfun_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read RCX s = word i /\ read RAX s = word j)
     (\s. read RIP s = word(pc+20) /\ read RSP s = stack /\ read RCX s = ht_pack 2 i j)
     ht_tf_step`,
  REWRITE_TAC[ht_tf_step;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TYFUN_EXEC (1--4) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_pack] THEN CONV_TAC WORD_RULE);;

let HT_TF_STEP_FRAME = prove
 (`!s t. ht_tf_step s t ==> ht_chn_regs s t /\ read R11 t = read R11 s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_tf_step;ht_chn_regs] THEN HT_READ_FRAME_TAC);;

let ht_tf_frame = new_definition
 `ht_tf_frame layout stack s t <=>
    ht_chn_regs s t /\ read R11 t = read R11 s /\ ht_protected (ht_ty_writes layout stack) s t`;;

let HT_TF_LINK = prove
 (`!layout stack s t u. ht_tf_step s t /\ ht_ty_frame layout stack t u ==>
    ht_tf_frame layout stack s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TF_STEP_FRAME) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ty_frame]) THEN
  REWRITE_TAC[ht_tf_frame;ht_chn_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;ht_chn_regs;READ_COMPONENT_COMPOSE]) THEN
  ASM_MESON_TAC[]);;

let ht_tyfun_spec =
 `!prior old layout us vs i x j y pc stack ra.
    ht_ty_site layout (pc+20) 110 stack /\ prior i x /\ prior j y
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_tyfun_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read RBX s = FST layout /\ read RCX s = word i /\ read RAX s = word j /\
           ht_known prior old layout us vs s)
      (ht_chn_answer layout prior old us vs (Fun x y) stack ra)
      (ht_tf_frame layout stack)`;;

let HT_TYFUN_MACHINE = prove
 (ht_tyfun_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPEC_ALL HT_TF_STEP) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TF_STEP_FRAME) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_chn_regs]) THEN
  MP_TAC (SPECL [`prior:num->type->bool`;`old:num->term->bool`;ht_chn_layout;
    `us:type list`;`vs:term list`;`ht_pack 2 i j`;`Fun x y`;`pc+20`;`stack:int64`;`ra:int64`]
    HT_TYBUILD_KNOWN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (SPEC_ALL HT_TYFUN_KEY) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ht_ty_site];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TYFUN_BYTES) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE] THEN
    MATCH_MP_TAC HT_CHN_SAME THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_chn_answer] THEN MATCH_MP_TAC HT_TF_LINK THEN
  EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;
