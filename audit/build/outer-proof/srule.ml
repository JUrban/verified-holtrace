(* The S validator in execution order. Each return consumes the
   caller's return address. Only the private pairs and stack may change. *)
needs "../outer-proof/sguard.ml";;
needs "../outer-proof/ssite.ml";;

let ht_srule_mc = new_definition
 `ht_srule_mc = APPEND ht_sguard_mc (APPEND ht_sbind_mc (APPEND ht_sranges_mc ht_sclaim_mc))`;;

let HT_SRULE_BYTES = prove
 (`!pc s. bytes_loaded s (word pc) ht_srule_mc <=>
           bytes_loaded s (word pc) ht_sguard_mc /\
           bytes_loaded s (word(pc+185)) ht_sbind_mc /\
           bytes_loaded s (word(pc+281)) ht_sranges_mc /\
           bytes_loaded s (word(pc+359)) ht_sclaim_mc`,
  REWRITE_TAC[ht_srule_mc;bytes_loaded_append;GSYM WORD_ADD;GSYM ADD_ASSOC;
    prove (`LENGTH ht_sguard_mc = 185`, REWRITE_TAC[ht_sguard_mc;LENGTH_APPEND;fst HT_SETOPEN_EXEC;fst HT_UNIQUE_EXEC;
       fst HT_SOPEN_EXEC] THEN ARITH_TAC);
    fst HT_SBIND_EXEC;fst HT_SRANGES_EXEC] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_SRANGES_KEEP = prove
 (`!s t. ht_sranges_frame s t ==>
    read memory t = read memory s /\ ht_claim_regs s t /\ read RSP t = read RSP s /\
    read RDX t = read RDX s /\ read RCX t = read RCX s /\ read R8 t = read R8 s`,
  REWRITE_TAC[ht_claim_regs;ht_sranges_frame] THEN HT_READ_FRAME_TAC);;

let ht_sr_fields = new_definition
 `ht_sr_fields ctx cells ends base masks i n u v x y s <=>
    read (memory :> bytes64 (word_add ctx (word 160))) s = word i /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word n /\
    read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
    read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
    read (memory :> bytes64 (word_add ctx (word 216))) s = base /\
    read (memory :> bytes64 (word_add ctx (word 248))) s = masks /\
    read (memory :> bytes64 (ht_cell ends i)) s = word u /\
    read (memory :> bytes64 (ht_cell ends (SUC i))) s = word(v+1) /\
    read (memory :> bytes64 (ht_cell ends n)) s = word x /\
    read (memory :> bytes64 (ht_cell ends (SUC n))) s = word(y+1)`;;

let ht_sr_area = new_definition
 `ht_sr_area stack p il = [(p:int64,16*LENGTH (il:(term#term)list));ht_sc_area stack 3145808]`;;

let ht_sr_post = new_definition
 `ht_sr_post stack p il s t <=> ht_claim_regs s t /\ ht_protected (ht_sr_area stack p il) s t`;;

let ht_sr_site = new_definition
 `ht_sr_site pc stack ctx slots cache wire base masks nodes named types p il roots
            tms cells ends i n u v x y s <=>
    ht_codes nodes /\ ht_codes types /\ 16*LENGTH il <= 2 EXP 64 /\
    nonoverlapping (word(pc+185),96) (p,16*LENGTH il) /\
    nonoverlapping (word(pc+359),451) (ht_sc_area stack 3145808) /\
    nonoverlapping (p,16*LENGTH il) (ht_sc_area stack 3145808) /\
    nonoverlapping (stack,8) (p,16*LENGTH il) /\
    (!t. ht_protected (ht_sr_area stack p il) s t ==>
       bytes_loaded t (word pc) ht_srule_mc /\
       ht_sr_fields ctx cells ends base masks i n u v x y t /\
       ht_sb_ready wire slots cache named types nodes tms t /\
       ht_cv_data (pc+435) ctx slots cache base nodes p (HActS masks named types []) roots t)`;;

let ht_sr_site_args =
 [`pc:num`;`stack:int64`;`ctx:int64`;`slots:int64`;`cache:int64`;`wire:int64`;`base:int64`;
  `masks:int64`;`nodes:num->ht_local->bool`;`named:num->term->bool`;`types:num->type->bool`;
  `p:int64`;`il:(term#term)list`;`roots:int64->ht_local->bool`;`tms:term list`;
  `cells:int64`;`ends:int64`;`i:num`;`n:num`;`u:num`;`v:num`;`x:num`;`y:num`];;

let ht_sr_site_tm =
 `ht_sr_site pc stack ctx slots cache wire base masks nodes named types p il roots
            tms cells ends i n u v x y s`;;

let HT_SR_INITIAL = prove
 (`!pc stack ctx slots cache wire base masks nodes named types p il roots tms cells ends i n u v x y s t.
    ht_sr_site pc stack ctx slots cache wire base masks nodes named types p il roots
            tms cells ends i n u v x y s /\ read memory t = read memory s ==>
    bytes_loaded s (word pc) ht_sguard_mc /\
    ht_sr_fields ctx cells ends base masks i n u v x y s /\
    nonoverlapping (stack,8) (p,16*LENGTH il) /\
    ht_sb_site (pc+185) wire slots cache named types nodes tms p (LENGTH il) t`,
  REWRITE_TAC[ht_sr_site;ht_sr_area;ht_sb_site;HT_SRULE_BYTES;ht_protected;ALL;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `s:x86state` th)) THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `z:x86state` th)) THEN
  ANTS_TAC THENL [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[];SIMP_TAC[]]);;

let HT_SR_KEEP = prove
 (`!pc stack ctx slots cache wire base masks nodes named types p il roots tms cells ends i n u v x y s t.
    ht_sr_site pc stack ctx slots cache wire base masks nodes named types p il roots
            tms cells ends i n u v x y s /\ ht_sr_post stack p il s t ==>
    ht_sr_site pc stack ctx slots cache wire base masks nodes named types p il roots
            tms cells ends i n u v x y t`,
  REWRITE_TAC[ht_sr_site;ht_sr_post;ht_protected] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:x86state` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let HT_SR_JOIN = prove
 (`!stack p il s t u. ht_sr_post stack p il s t /\ ht_sr_post stack p il t u ==>
    ht_sr_post stack p il s u`,
  REWRITE_TAC[ht_sr_post;ht_claim_regs;ht_protected] THEN MESON_TAC[]);;

let HT_SR_RO = prove
 (`!stack p il s t. read memory t = read memory s /\ ht_claim_regs s t ==>
    ht_sr_post stack p il s t`,
  REWRITE_TAC[ht_sr_post;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_SR_BIND = prove
 (`!stack p il s t. ht_sb_frame p (LENGTH il) s t ==> ht_sr_post stack p il s t`,
  REWRITE_TAC[ht_sr_post;ht_sr_area;ht_sb_frame;ht_protected;ALL] THEN MESON_TAC[]);;

let HT_SR_CLAIM = prove
 (`!stack p il s t. ht_sc_post stack 3145808 s t ==> ht_sr_post stack p il s t`,
  REWRITE_TAC[ht_sr_post;ht_sr_area;ht_sc_post;ht_sm_args_keep;ht_protected;ALL] THEN MESON_TAC[]);;

let HT_SR_VIEW = prove
 (`!pc stack ctx slots cache wire base masks nodes named types p il roots tms cells ends i n u v x y s.
    ht_sr_site pc stack ctx slots cache wire base masks nodes named types p il roots
            tms cells ends i n u v x y s ==>
    bytes_loaded s (word(pc+281)) ht_sranges_mc /\
    ht_sr_fields ctx cells ends base masks i n u v x y s`,
  REWRITE_TAC[ht_sr_site;ht_protected;HT_SRULE_BYTES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `s:x86state` th)) THEN SIMP_TAC[]);;

let ht_sr_attach_spec =
 `!pc stack ctx slots cache wire base masks nodes named types p il roots tms cells ends i n u v x y s.
    ht_sr_site pc stack ctx slots cache wire base masks nodes named types p il roots
            tms cells ends i n u v x y s /\
    ht_sc_args ctx base p (HActS masks named types il) s /\ ht_sm_pairs nodes (read memory s) p il ==>
    ht_sl_env (pc+359) stack ctx slots cache base nodes p (HActS masks named types il) roots s`;;

let HT_SR_PREFIX = REWRITE_RULE[ADD_CLAUSES]
  (BYTES_LOADED_SUBPROGRAM_RULE ht_sclaim_mc ht_sclaim_head 0);;

let HT_SR_ATTACH = prove
 (ht_sr_attach_spec,
  REWRITE_TAC[ht_sr_site;ht_sl_env;ht_act_size;ht_act_ok;ARITH_RULE `197+254 = 451`;HT_SRULE_BYTES;ARITH_RULE `(pc+359)+76 = pc+435`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPEC `z:x86state` th)) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;ALL]) THEN
    REWRITE_TAC[ht_protected;ht_sr_area;ALL] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_cv_data;ht_sc_codes;ht_act_reads;ht_sm_reads;ht_sm_pairs] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HT_SR_PREFIX] THEN MATCH_MP_TAC HT_SM_PAIR_KEEP THEN EXISTS_TAC `s:x86state` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN
  EXISTS_TAC `[ht_sc_area stack 3145808]` THEN ASM_REWRITE_TAC[ALL]);;
