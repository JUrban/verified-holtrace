(* Establish the comparison's stable view from concrete disjoint
   arrays and the same projected graph used by close and alpha. *)
needs "../outer-proof/sreturn.ml";;

let ht_sm_pair_keep_spec =
 `!il nodes p s t.
    ht_same_words (p,16*LENGTH il) s t /\ ht_sm_pairs nodes (read memory s) p il ==>
    ht_sm_pairs nodes (read memory t) p il`;;

let ht_sm_key_keep_spec =
 `!named types nodes ks q cap base tbl masks i a w s t.
    ht_mstore named types nodes ks q cap base tbl masks s /\ nodes (val i) a /\
    cap < 2 EXP 31 /\ ht_protected [(w,3145728)] s t /\
    nonoverlapping (base,16*cap) (w,3145728) /\ nonoverlapping (masks,4*(cap+1)) (w,3145728)
    ==> ht_lkey named types nodes (read (memory :> bytes64 (ht_key_addr base i)) t) a /\
        read (memory :> bytes32 (word_add masks (word(4 * val i)))) t =
           ht_proj_mask (ht_named_id named) a`;;

let ht_sm_prepare_spec =
 `!pc base masks nodes named types p il w s q cap tbl ks.
    ht_mstore named types nodes ks q cap base tbl masks s /\ cap < 2 EXP 31 /\
    ht_codes types /\ ht_sm_pairs nodes (read memory s) p il /\ LENGTH il < 2 EXP 64 /\
    bytes_loaded s (word pc) ht_smatch_mc /\
    nonoverlapping (word pc,254) (w,3145728) /\ nonoverlapping (p,16*LENGTH il) (w,3145728) /\
    nonoverlapping (base,16*cap) (w,3145728) /\ nonoverlapping (masks,4*(cap+1)) (w,3145728)
    ==> ht_sm_site pc base masks nodes named types p il w s`;;

let HT_SM_PAIR_KEEP = prove
 (ht_sm_pair_keep_spec,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[ht_sm_pairs];FIRST_X_ASSUM (LABEL_TAC "ih")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sm_pairs;ht_same_words;LENGTH;READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "words") STRIP_ASSUME_TAC) THEN
  USE_THEN "words" (fun th -> MAP_EVERY (fun i ->
    ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] (MATCH_MP (SPEC i th)
      (ARITH_RULE (lhand(concl(SPEC i th))))))) [`0`;`8`]) THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "ih" (fun th ->
    MATCH_MP_TAC(SPECL [`nodes:num->ht_local->bool`;`word_add p (word 16):int64`;
        `s:x86state`;`t':x86state`] th)) THEN
  ASM_REWRITE_TAC[ht_same_words;READ_COMPONENT_COMPOSE;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REPEAT STRIP_TAC THEN USE_THEN "words" MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let HT_SM_KEY_KEEP = prove
 (ht_sm_key_keep_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ks:int64 list`;`q:int64`;`cap:num`;`base:int64`;
      `tbl:int64`;`masks:int64`;`val(i:int64)`;`a:ht_local`;`s:x86state`] HT_MCLOSE_READ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[WORD_VAL] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `ht_key_addr base i = word_add base (word(16*(val i-1)))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`base:int64`;`val(i:int64)`] HT_KEY_ADDR) THEN ASM_REWRITE_TAC[WORD_VAL];ALL_TAC] THEN
  UNDISCH_TAC `ht_protected [(w,3145728)] s t` THEN REWRITE_TAC[ht_protected;ALL] THEN
  DISCH_THEN (fun th ->
    MP_TAC(SPECL [`ht_key_addr base i`;`8`] th) THEN
    MP_TAC(SPECL [`word_add masks (word(4 * val(i:int64))):int64`;`4`] th)) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  REWRITE_TAC[bytes32;bytes64;READ_COMPONENT_COMPOSE] THEN DISCH_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;DISCH_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes32;bytes64;READ_COMPONENT_COMPOSE]) THEN
  ASM_MESON_TAC[]);;

let HT_SM_PREPARE = prove
 (ht_sm_prepare_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_graph] o CONJUNCT1 o
    REWRITE_RULE[ht_mstore] o check (fun th -> fst(strip_comb(concl th)) = `ht_mstore`)) THEN
  ASM_REWRITE_TAC[ht_sm_site] THEN X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  REWRITE_TAC[ht_sm_reads] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`[(w:int64,3145728)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ALL;fst HT_SMATCH_EXEC;ht_input;GSYM bytes_loaded];
    MATCH_MP_TAC HT_SM_PAIR_KEEP THEN EXISTS_TAC `s:x86state` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN
    EXISTS_TAC `[(w:int64,3145728)]` THEN ASM_REWRITE_TAC[ALL];
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_SM_KEY_KEEP THEN
    MAP_EVERY EXISTS_TAC [`ks:int64 list`;`q:int64`;`cap:num`;`tbl:int64`;`w:int64`;`s:x86state`] THEN
    ASM_REWRITE_TAC[]]);;

let ht_smatch_model_spec =
 `!pc base masks nodes named types p il stack ra a b l r q cap tbl ks.
    nodes (val a) (ht_localize l []) /\ nodes (val b) (ht_localize r []) /\
    cap < 2 EXP 31 /\ ht_codes types /\ LENGTH il < 2 EXP 64 /\
    nonoverlapping (word pc,254) (ht_visit_area stack,3145728) /\
    nonoverlapping (p,16*LENGTH il) (ht_visit_area stack,3145728) /\
    nonoverlapping (base,16*cap) (ht_visit_area stack,3145728) /\
    nonoverlapping (masks,4*(cap+1)) (ht_visit_area stack,3145728)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_smatch_mc /\
          ht_mstore named types nodes ks q cap base tbl masks s /\
          ht_sm_pairs nodes (read memory s) p il /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = base /\ read RSI s = masks /\ read RDX s = p /\
          read RCX s = word(LENGTH il) /\ read R8 s = word_zx (ht_smask (ht_named_id named) il) /\
          read R9 s = a /\ read R10 s = b)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ACONV (VSUBST il l) r))
     (ht_sm_post stack)`;;

let HT_SMATCH_MODEL = prove
 (ht_smatch_model_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`base:int64`;`masks:int64`;`nodes:num->ht_local->bool`;
      `named:num->term->bool`;`types:num->type->bool`;`p:int64`;`il:(term#term)list`;
      `ht_visit_area stack`;`stack:int64`;`ra:int64`;`a:int64`;`b:int64`;
      `ht_localize l []`;`ht_localize r []`] HT_SMATCH_SUBROUTINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SM_PREPARE THEN
    MAP_EVERY EXISTS_TAC [`q:int64`;`cap:num`;`tbl:int64`;`ks:int64 list`] THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN REWRITE_TAC[HT_SIMAGE;HT_LOCAL_ACONV] THEN DISCH_TAC THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]]);;
