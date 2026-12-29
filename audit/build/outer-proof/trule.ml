(* Type instantiation through all stages of the claim. *)
needs "../outer-proof/tguard.ml";;
needs "../outer-proof/tclaim_step.ml";;

let ht_tclaim_mc = define_word_list "ht_tclaim_mc"
  (mk_list(dest_list(rhs(concl ht_sclaim_head)) @ dest_list(rhs(concl ht_tmatch_mc)),`:byte`));;

let HT_TM_PAIR_KEEP = prove
 (`!il types p s t.
    ht_same_words (p,16*LENGTH il) s t /\ ht_tm_pairs types (read memory s) p il ==>
    ht_tm_pairs types (read memory t) p il`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[ht_tm_pairs];FIRST_X_ASSUM (LABEL_TAC "ih")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tm_pairs;ht_same_words;LENGTH;READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "words") STRIP_ASSUME_TAC) THEN
  USE_THEN "words" (fun th -> MAP_EVERY (fun i ->
    ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] (MATCH_MP (SPEC i th)
      (ARITH_RULE (lhand(concl(SPEC i th))))))) [`0`;`8`]) THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "ih" (fun th ->
    MATCH_MP_TAC(SPECL [`types:num->type->bool`;`word_add p (word 16):int64`;
        `s:x86state`;`t':x86state`] th)) THEN
  ASM_REWRITE_TAC[ht_same_words;READ_COMPONENT_COMPOSE;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REPEAT STRIP_TAC THEN USE_THEN "words" MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let ht_trule_mc = new_definition
 `ht_trule_mc = APPEND ht_tguard_mc (APPEND ht_tbind_mc (APPEND ht_tranges_mc ht_tclaim_mc))`;;

let HT_TRULE_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) ht_trule_mc <=>
           bytes_loaded s (word pc) ht_tguard_mc /\
           bytes_loaded s (word(pc+182)) ht_tbind_mc /\
           bytes_loaded s (word(pc+251)) ht_tranges_mc /\
           bytes_loaded s (word(pc+329)) ht_tclaim_mc`,
  REWRITE_TAC[ht_trule_mc;bytes_loaded_append;GSYM WORD_ADD;GSYM ADD_ASSOC;
    prove (`LENGTH ht_tguard_mc = 182`, REWRITE_TAC[ht_tguard_mc;LENGTH_APPEND;fst HT_SETOPEN_EXEC;fst HT_UNIQUE_EXEC;
       fst HT_TOPEN_EXEC] THEN ARITH_TAC);
    fst HT_TBIND_EXEC;fst HT_TRANGES_EXEC] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_TRANGES_KEEP = prove
 (`!s t. ht_tranges_frame s t ==>
    read memory t = read memory s /\ ht_claim_regs s t /\ read RSP t = read RSP s /\
    read RDX t = read RDX s /\ read RCX t = read RCX s`,
  REWRITE_TAC[ht_claim_regs;ht_tranges_frame] THEN HT_READ_FRAME_TAC);;

let ht_tr_fields = new_definition
 `ht_tr_fields ctx cells ends base wire i n u v x y s <=>
    read (memory :> bytes64 (word_add ctx (word 160))) s = word i /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
    read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
    read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
    read (memory :> bytes64 (word_add ctx (word 216))) s = base /\
    read (memory :> bytes64 (word_add ctx (word 64))) s = wire /\
    read (memory :> bytes64 (ht_cell ends i)) s = word u /\
    read (memory :> bytes64 (ht_cell ends (SUC i))) s = word(v+1) /\
    read (memory :> bytes64 (ht_cell ends n)) s = word x /\
    read (memory :> bytes64 (ht_cell ends (SUC n))) s = word(y+1)`;;

let ht_tr_area = new_definition
 `ht_tr_area stack p il = [(p:int64,16*LENGTH (il:(type#type)list));ht_sc_area stack 3145808]`;;

let ht_tr_post = new_definition
 `ht_tr_post stack p il s t <=> ht_claim_regs s t /\ ht_protected (ht_tr_area stack p il) s t`;;

let ht_tr_site = new_definition
 `ht_tr_site pc stack ctx slots cache wire base tb nodes named types names p il roots
            tys tslots cells ends i n u v x y s <=>
    ht_codes names /\ ht_codes types /\ 16*LENGTH il <= 2 EXP 64 /\
    nonoverlapping (word(pc+182),69) (p,16*LENGTH il) /\
    nonoverlapping (word(pc+329),813) (ht_sc_area stack 3145808) /\
    nonoverlapping (p,16*LENGTH il) (ht_sc_area stack 3145808) /\
    nonoverlapping (stack,8) (p,16*LENGTH il) /\
    (!t. ht_protected (ht_tr_area stack p il) s t ==>
       bytes_loaded t (word pc) ht_trule_mc /\
       ht_tr_fields ctx cells ends base wire i n u v x y t /\
       ht_tb_ready tb tslots types tys t /\
       ht_cv_data (pc+405) ctx slots cache base nodes p (HActT wire tb named types names []) roots t)`;;

let ht_tr_site_args =
 [`pc:num`;`stack:int64`;`ctx:int64`;`slots:int64`;`cache:int64`;`wire:int64`;`base:int64`;
  `tb:int64`;`nodes:num->ht_local->bool`;`named:num->term->bool`;`types:num->type->bool`;`names:num->string->bool`;
  `p:int64`;`il:(type#type)list`;`roots:int64->ht_local->bool`;`tys:type list`;`tslots:int64`;
  `cells:int64`;`ends:int64`;`i:num`;`n:num`;`u:num`;`v:num`;`x:num`;`y:num`];;

let ht_tr_site_tm =
 `ht_tr_site pc stack ctx slots cache wire base tb nodes named types names p il roots
            tys tslots cells ends i n u v x y s`;;

let HT_TR_INITIAL = prove
 (`!pc stack ctx slots cache wire base tb nodes named types names p il roots tys tslots cells ends i n u v x y s t.
    ht_tr_site pc stack ctx slots cache wire base tb nodes named types names p il roots
            tys tslots cells ends i n u v x y s /\ read memory t = read memory s ==>
    bytes_loaded s (word pc) ht_tguard_mc /\
    ht_tr_fields ctx cells ends base wire i n u v x y s /\
    nonoverlapping (stack,8) (p,16*LENGTH il) /\
    ht_tb_site (pc+182) tb tslots types tys p (LENGTH il) t`,
  REWRITE_TAC[ht_tr_site;ht_tr_area;ht_tb_site;HT_TRULE_BYTES;ht_protected;ALL;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `s:x86state` th)) THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `z:x86state` th)) THEN
  ANTS_TAC THENL [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[];SIMP_TAC[]]);;

let HT_TR_KEEP = prove
 (`!pc stack ctx slots cache wire base tb nodes named types names p il roots tys tslots cells ends i n u v x y s t.
    ht_tr_site pc stack ctx slots cache wire base tb nodes named types names p il roots
            tys tslots cells ends i n u v x y s /\ ht_tr_post stack p il s t ==>
    ht_tr_site pc stack ctx slots cache wire base tb nodes named types names p il roots
            tys tslots cells ends i n u v x y t`,
  REWRITE_TAC[ht_tr_site;ht_tr_post;ht_protected] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:x86state` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let HT_TR_JOIN = prove
 (`!stack p il s t u. ht_tr_post stack p il s t /\ ht_tr_post stack p il t u ==>
    ht_tr_post stack p il s u`,
  REWRITE_TAC[ht_tr_post;ht_claim_regs;ht_protected] THEN MESON_TAC[]);;

let HT_TR_RO = prove
 (`!stack p il s t. read memory t = read memory s /\ ht_claim_regs s t ==>
    ht_tr_post stack p il s t`,
  REWRITE_TAC[ht_tr_post;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_TR_BIND = prove
 (`!stack p il s t. ht_sb_frame p (LENGTH il) s t ==> ht_tr_post stack p il s t`,
  REWRITE_TAC[ht_tr_post;ht_tr_area;ht_sb_frame;ht_protected;ALL] THEN MESON_TAC[]);;

let HT_TR_CLAIM = prove
 (`!stack p il s t. ht_sc_post stack 3145808 s t ==> ht_tr_post stack p il s t`,
  REWRITE_TAC[ht_tr_post;ht_tr_area;ht_sc_post;ht_sm_args_keep;ht_protected;ALL] THEN MESON_TAC[]);;

let HT_TR_VIEW = prove
 (`!pc stack ctx slots cache wire base tb nodes named types names p il roots tys tslots cells ends i n u v x y s.
    ht_tr_site pc stack ctx slots cache wire base tb nodes named types names p il roots
            tys tslots cells ends i n u v x y s ==>
    bytes_loaded s (word(pc+251)) ht_tranges_mc /\
    ht_tr_fields ctx cells ends base wire i n u v x y s`,
  REWRITE_TAC[ht_tr_site;ht_protected;HT_TRULE_BYTES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `s:x86state` th)) THEN SIMP_TAC[]);;

let ht_tr_attach_spec =
 `!pc stack ctx slots cache wire base tb nodes named types names p il roots tys tslots cells ends i n u v x y s.
    ht_tr_site pc stack ctx slots cache wire base tb nodes named types names p il roots
            tys tslots cells ends i n u v x y s /\
    ht_sc_args ctx base p (HActT wire tb named types names il) s /\ ht_tm_pairs types (read memory s) p il ==>
    ht_sl_env (pc+329) stack ctx slots cache base nodes p (HActT wire tb named types names il) roots s`;;

let HT_TR_PREFIX = REWRITE_RULE[ADD_CLAUSES]
  (BYTES_LOADED_SUBPROGRAM_RULE ht_tclaim_mc ht_sclaim_head 0);;

let HT_TR_ATTACH = prove
 (ht_tr_attach_spec,
  REWRITE_TAC[ht_tr_site;ht_sl_env;ht_act_size;ht_act_ok;ARITH_RULE `197+616 = 813`;HT_TRULE_BYTES;ARITH_RULE `(pc+329)+76 = pc+405`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `z:x86state` th)) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;ALL]) THEN
    REWRITE_TAC[ht_protected;ht_tr_area;ALL] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_cv_data;ht_sc_codes;ht_act_reads;ht_tm_reads;ht_tm_pairs] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HT_TR_PREFIX] THEN MATCH_MP_TAC HT_TM_PAIR_KEEP THEN EXISTS_TAC `s:x86state` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN
  EXISTS_TAC `[ht_sc_area stack 3145808]` THEN ASM_REWRITE_TAC[ALL]);;
