(* The post-dispatch obligations follow from a successful abstract
   step and the existing concrete queue. No second parse is needed. *)
needs "../outer-proof/opaque_post.ml";;
needs "../outer-proof/inst_hold.ml";;

let HT_OG_ABS_SHAPE = prove
 (`!st args tys tms db ns pending.
    ht_set_advance (CONS 102 args) st = SOME(tys,tms,db,ns,pending)
    ==> ?x ty b more. tms = CONS (Abs x ty b) more`,
  REWRITE_TAC[FORALL_PAIR_THM;HT_SET_ADVANCE;ht_kind;HD;ARITH_EQ;
     ht_read_tmline;HT_BIND;HT_TYPED_NODE;option_INJ;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let HT_OG_RULE_SHAPE = prove
 (`!st args tys tms db ns pending.
    ht_set_advance (CONS 70 args) st = SOME(tys,tms,db,ns,pending)
    ==> ?t j. pending = SOME(HAbs t j)`,
  REWRITE_TAC[FORALL_PAIR_THM;HT_SET_ADVANCE;ht_kind;HD;ARITH_EQ] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[HT_BIND;ht_read_inference;HT_READ_ABS;ht_sub_rule;ARITH_EQ;option_INJ;PAIR_EQ;option_DISTINCT] THEN
  MESON_TAC[]);;

let HT_OG_INST_SHAPE = prove
 (`!st args tys tms db ns pending.
    ht_set_advance (CONS 83 args) st = SOME(tys,tms,db,ns,pending)
    ==> ?j il. pending = SOME(HInst j il)`,
  REWRITE_TAC[FORALL_PAIR_THM;HT_SET_ADVANCE;ht_kind;HD;ARITH_EQ] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[HT_BIND;ht_read_inference;HT_READ_ABS;ht_sub_rule;ARITH_EQ;option_INJ;PAIR_EQ;option_DISTINCT] THEN
  MESON_TAC[]);;

let HT_OG_RULE_SLOT = prove
 (`!ctx tys tms db ns x j ps s.
    ht_stash ctx (tys,tms,db,ns,SOME(HAbs x j)) ps s ==>
    ?i. ht_slot tms i x /\ read (memory :> bytes64 (word_add ctx (word 160))) s = word i`,
  REWRITE_TAC[ht_stash;ht_queued;option_INJ;option_DISTINCT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ht_saved_rule tys tms (LENGTH(db:(term list#term)list)) k x' y ps r` THEN
  SUBST_ALL_TAC (SYM (ASSUME `HAbs x j = r`)) THEN
  REWRITE_TAC[ht_saved_rule;distinctness "ht_rule";injectivity "ht_rule"] THEN ASM_MESON_TAC[]);;

let HT_OG_SUB_SLOTS = prove
 (`!ctx tys tms db ns j il ps s.
    ht_stash ctx (tys,tms,db,ns,SOME(HInst j il)) ps s ==> ht_pair_slots tms ps il`,
  REWRITE_TAC[ht_stash;option_INJ;option_DISTINCT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ht_saved_rule tys tms (LENGTH(db:(term list#term)list)) k x y ps r` THEN
  SUBST_ALL_TAC (SYM (ASSUME `HInst j il = r`)) THEN
  REWRITE_TAC[ht_saved_rule;distinctness "ht_rule";injectivity "ht_rule"] THEN MESON_TAC[]);;

let HT_OG_SUB_MEMORY = prove
 (`!ctx tys tms db ns j il ps s p cap.
    ht_stash ctx (tys,tms,db,ns,SOME(HInst j il)) ps s /\
    ht_i_pairs ctx p cap (SOME(HInst j il)) ps s /\ cap < 2 EXP 64
    ==> 2 * LENGTH il < 2 EXP 64 /\
        read (memory :> bytes64 (word_add ctx (word 288))) s = p /\
        read (memory :> bytes64 (word_add ctx (word 304))) s = word(2*LENGTH il) /\
        ht_sb_input tms p il s`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ht_i_pending (SOME(HInst j il))` ASSUME_TAC THENL
   [REWRITE_TAC[ht_i_pending] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_i_pairs] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
     STRIP_ASSUME_TAC(MATCH_MP HT_SB_INPUT (CONJ (MATCH_MP HT_OG_SUB_SLOTS th) h)))) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_OG_NEED = prove
 (`!st k args ctx tys tms db ns pending ps s p cap.
    ht_set_advance (CONS k args) st = SOME(tys,tms,db,ns,pending) /\
    ht_og_ready ctx tms s /\ ht_stash ctx (tys,tms,db,ns,pending) ps s /\
    ht_i_pairs ctx p cap pending ps s /\ cap < 2 EXP 64
    ==> ht_og_need k ctx (tys,tms,db,ns,pending) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "advance") STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[ht_og_need] THEN REPEAT CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
   [REMOVE_THEN "advance" (MATCH_ACCEPT_TAC o MATCH_MP HT_OG_ABS_SHAPE);
    REMOVE_THEN "advance" (STRIP_ASSUME_TAC o MATCH_MP HT_OG_RULE_SHAPE) THEN
    SUBST_ALL_TAC (ASSUME `pending = SOME(HAbs t j)`) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HT_OG_RULE_SLOT) THEN
    MAP_EVERY EXISTS_TAC [`i:num`;`t:term`;`j:num`] THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "advance" (STRIP_ASSUME_TAC o MATCH_MP HT_OG_INST_SHAPE) THEN
    SUBST_ALL_TAC (ASSUME `pending = SOME(HInst j il)`) THEN
    MAP_EVERY EXISTS_TAC [`j:num`;`il:(term#term)list`;`p:int64`] THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_OG_SUB_MEMORY THEN
    MAP_EVERY EXISTS_TAC [`tys:type list`;`db:(term list#term)list`;`ns:(num list)list`;
                          `j:num`;`ps:(num#num)list`;`cap:num`] THEN ASM_REWRITE_TAC[]]);;

let HT_OG_OFFSET = prove
 (`!pc. word_sub (word(pc+15185)) (word 15104):int64 = word(pc+81) /\
        word_sub (word(pc+15185)) (word 15126):int64 = word(pc+59)`,
  GEN_TAC THEN REWRITE_TAC[WORD_ADD;ht_og_neg;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV);;

let ht_og_import_spec =
 `!pc ctx k args st env fresh tys tms db ns pending ps p cap z.
   k < 256 /\ ~(k = 100) /\ ~(k = 67) /\ (k = 116 ==> ~fresh) ==>
   ensures x86
     (\s. bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
          read RBX s = ctx /\ read RIP s = word(pc+15190) /\ read RAX s = z /\
          (~(z = word 0) ==>
            ht_set_advance (CONS k args) st = SOME(tys,tms,db,ns,pending) /\
            ht_og_ready ctx tms s /\ ht_stash ctx (tys,tms,db,ns,pending) ps s /\
            ht_i_pairs ctx p cap pending ps s /\ cap < 2 EXP 64 /\
            read (memory :> bytes64 (word_add ctx (word 400))) s = word k))
     (\s. read RIP s = word(pc+81) /\ read RAX s = word 0 \/
          read RIP s = word(pc+59) /\ ~(z = word 0) /\
          ht_opaque_advance (CONS k args) (ht_attach env fresh st) =
            SOME(ht_attach env (ht_overlay_flag (CONS k args) fresh) (tys,tms,db,ns,pending)))
     ht_og_saved`;;

let HT_OG_IMPORT = prove
 (ht_og_import_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc+15185`;`ctx:int64`;`k:num`;
      `(tys:type list,tms:term list,db:(term list#term)list,ns:(num list)list,pending:ht_rule option)`;
      `z:int64`] HT_OG_POST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ARITH_RULE `(pc+15185)+5=pc+15190`] THEN
    DISCH_TAC THEN FIRST_X_ASSUM (fun th -> STRIP_ASSUME_TAC(MP th (ASSUME `~(z:int64 = word 0)`))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OG_NEED THEN
    MAP_EVERY EXISTS_TAC [`st:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
      `args:num list`;`ps:(num#num)list`;`p:int64`;`cap:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ht_og_post_out;HT_OG_OFFSET] THEN STRIP_TAC THEN
  ht_og_now THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN MATCH_MP_TAC HT_IMPORT_STEP THEN
  ASM_SIMP_TAC[]);;
