needs "../../proof/near_probe.ml";;
(* Intern a projected node and publish its free-variable mask on insertion. *)
needs "../../proof/free_mask.ml";;
needs "../../proof/bind.ml";;
needs "../../proof/pair.ml";;

let ht_lintern_mc = define_assert_from_elf "ht_lintern_mc" "../lintern.o"
 ([0x57;0x49;0x89;0xd3;0x48;0x89;0xf1;0x48;0x8b;0x77;0x08;0x48;
   0x8b;0x57;0x10;0x4c;0x8b;0x47;0x18;0x48;0x8b;0x3f;0xe8;0x13;
   0x00;0x00;0x00;0x5f;0x48;0x39;0xf0;0x76;0x0c;0x48;0x89;0x47;
   0x08;0x48;0x8b;0x57;0x20;0x44;0x89;0x1c;0x82;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_near_mc))));;

let HT_LINTERN_EXEC = X86_MK_EXEC_RULE ht_lintern_mc;;

(* Abstract over the graph's mask function and bucket assignment. This
   call probes the physical bucket only for k and either leaves the graph
   unchanged, fails, or appends precisely k. *)
let ht_gbind = new_definition
 `ht_gbind hash named types nodes ks cap base tbl t k s <=>
    read RAX s = word 0 \/
    (nodes (val(read RAX s)) t /\
     ht_dictionary hash cap base tbl (2 EXP 28) ks s) \/
    (val(read RAX s) = SUC(LENGTH ks) /\
     ht_graph (ht_lkey named types) (ht_add_graph nodes (SUC(LENGTH ks)) t)
              (CONS k ks) /\
     ht_dictionary hash cap base tbl (2 EXP 28) (CONS k ks) s)`;;

let ht_gbind_spec =
 `!hash named types nodes ks cap base tbl t k s.
    ht_codes named /\ ht_codes types /\
    ht_graph (ht_lkey named types) nodes ks /\ ht_lkey named types nodes k t /\
    LENGTH ks <= cap /\ cap < 2 EXP 31 /\
    ht_intern_result hash ks base tbl (2 EXP 28) (ht_intern hash cap ks k) s
    ==> ht_gbind hash named types nodes ks cap base tbl t k s`;;


let HT_GBIND = prove
 (ht_gbind_spec,
  REWRITE_TAC[ht_intern;LET_DEF;LET_END_DEF;HT_ID_MISS;ht_gbind] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[ht_intern_result] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  (SUBGOAL_THEN `ht_codec (ht_lkey named types)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HT_LCODEC];ALL_TAC]) THENL
   [DISJ2_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `ht_graph (ht_lkey named types)
      (ht_add_graph nodes (SUC(LENGTH ks)) t) (CONS k ks)` ASSUME_TAC THENL
     [MATCH_MP_TAC HT_GRAPH_CONS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[ht_dictionary;LENGTH;LE_SUC_LT;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < c /\ c < 2 EXP 31 ==> SUC n < 2 EXP 64`] THEN
    ASM_MESON_TAC[ht_graph;LE_SUC_LT];
    ALL_TAC] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN
  MP_TAC(SPEC `ht_id (hash:int64->num) ks k` num_CASES) THEN
  ASM_REWRITE_TAC[HT_ID_MISS] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (fun th ->
    ASSUME_TAC(MATCH_MP HT_ID_HIT th) THEN SUBST1_TAC th)) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_RECORD_BOUND) THEN
  SUBGOAL_THEN `SUC j < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[ht_dictionary;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ht_lkey named types`;`nodes:num->ht_local->bool`;
      `ks:int64 list`;`k:int64`;`t:ht_local`;`SUC j`] HT_GRAPH_KEY) THEN
    ASM_REWRITE_TAC[SUC_INJ;UNWIND_THM1;UNWIND_THM2];
    FIRST_ASSUM (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[ht_graph])]);;

let ht_gmasks = new_definition
 `ht_gmasks (mask:ht_local->int32) nodes n masks s <=>
    !i. i <= n ==> !x. nodes i x ==>
       read (memory :> bytes32 (word_add masks (word(4*i)))) s =
       mask x`;;

let ht_gstore = new_definition
 `ht_gstore hash mask named types nodes ks p cap base tbl masks s <=>
    ht_graph (ht_lkey named types) nodes ks /\
    read (memory :> bytes64 p) s = base /\
    read (memory :> bytes64 (word_add p (word 8))) s = word(LENGTH ks) /\
    read (memory :> bytes64 (word_add p (word 16))) s = word cap /\
    read (memory :> bytes64 (word_add p (word 24))) s = tbl /\
    read (memory :> bytes64 (word_add p (word 32))) s = masks /\
    ht_dictionary hash cap base tbl (2 EXP 28) ks s /\
    ht_gmasks (mask:ht_local->int32) nodes (LENGTH ks) masks s`;;

let ht_goutput = new_definition
 `ht_goutput hash mask named types nodes ks t k p cap base tbl masks s <=>
    read RAX s = word 0 \/
    ?ns ws. ht_gstore hash mask named types ns ws p cap base tbl masks s /\
            ns (val(read RAX s)) t /\
            ((ns = nodes /\ ws = ks) \/
             (ns = ht_add_graph nodes (SUC (LENGTH ks)) t /\ ws = CONS k ks))`;;

let ht_gintern_spec =
 `!hash mask named types nodes ks p cap base tbl masks t k flag pc stack ra.
    ht_near cap k = hash k /\ ht_codes named /\ ht_codes types /\
    ht_lkey named types nodes k t /\
    word_zx (flag:int64) = mask t /\
    cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(p,40);(masks,4*(cap+1))]
                            [(base,16*cap);(tbl,8*(2 EXP 28))] /\
    nonoverlapping (p,40) (masks,4*(cap+1)) /\
    nonoverlapping (word pc,LENGTH ht_lintern_mc) (word_sub stack (word 16),16) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_lintern_mc);(word_sub stack (word 16),24)]
                 [(p,40);(masks,4*(cap+1));(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_lintern_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [p;k;flag] s /\
           ht_gstore hash mask named types nodes ks p cap base tbl masks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RDI s = p /\ ht_goutput hash mask named types nodes ks t k p cap base tbl masks s)
      (MAYCHANGE [RIP;RSP;RDI;RSI;RAX;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add p (word 8))] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 16),16);
                  memory :> bytes(masks,4*(cap+1));
                  memory :> bytes(tbl,8*(2 EXP 28));memory :> bytes(base,16*cap)])`;;


let HT_GINTERN = prove
 (ht_gintern_spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_LINTERN_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_gstore;ht_dictionary;ht_gmasks;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN GLOBALIZE_PRECONDITION_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(ks:int64 list)):int64) = LENGTH ks /\
                cap <= 2 EXP 60` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`cap:num`;`k:int64`] HT_NEAR_BOUND) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_LINTERN_EXEC (1--8) THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_lintern_mc,HT_LINTERN_EXEC,46,ht_near_mc,REWRITE_RULE[HT_STORAGE;ht_heads] HT_NEAR_GENERAL)
   [`hash:int64->num`;`ks:int64 list`;`k:int64`;`base:int64`;`cap:num`;`tbl:int64`;`pc + 46`;
    `word_sub stack (word 16):int64`;`word(pc+27):int64`] 9 THEN
  HT_PAIR_STACK_TAC THEN
  MP_TAC(SPECL [`hash:int64->num`;`named:num->term->bool`;`types:num->type->bool`;
      `nodes:num->ht_local->bool`;`ks:int64 list`;`cap:num`;`base:int64`;`tbl:int64`;
      `t:ht_local`;`k:int64`;`s9:x86state`] HT_GBIND) THEN
  ASM_REWRITE_TAC[ht_gbind;ht_dictionary;HT_STORAGE;ht_heads] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [X86_STEPS_TAC HT_LINTERN_EXEC [10;11;12] THEN HT_PAIR_STACK_TAC;
    SUBGOAL_THEN `val(read RAX s9) <= LENGTH(ks:int64 list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_GRAPH_BOUND];ALL_TAC] THEN
    SUBGOAL_THEN `?r:int64. read RAX s9 = r` (X_CHOOSE_TAC `r:int64`) THENL
     [MESON_TAC[];ALL_TAC] THEN
    X86_STEPS_TAC HT_LINTERN_EXEC [10;11;12] THEN HT_PAIR_STACK_TAC;
    ALL_TAC] THENL
   [SUBGOAL_THEN `0 < LENGTH(ks:int64 list) \/
        val(word_sub (word 0) (word(LENGTH ks)):int64) = 0`
     (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
     [REWRITE_TAC[VAL_EQ_0;WORD_SUB_EQ_0] THEN
      ASM_CASES_TAC `LENGTH(ks:int64 list) = 0` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    X86_STEPS_TAC HT_LINTERN_EXEC [13] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_goutput] THEN RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_sub s (word 8):int64 = word_add (word_sub s (word 16)) (word 8)`]) THEN
  MONOTONE_MAYCHANGE_TAC;
    SUBGOAL_THEN `val r < LENGTH(ks:int64 list) \/
         val(word_sub r (word(LENGTH ks)):int64) = 0`
     (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
     [REWRITE_TAC[VAL_EQ_0;WORD_SUB_EQ_0;GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `val(read RAX s12) <= LENGTH(ks:int64 list)` THEN
      ASM_REWRITE_TAC[LE_LT];ALL_TAC] THEN
    X86_STEPS_TAC HT_LINTERN_EXEC [13] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_goutput] THEN CONJ_TAC THENL
     [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`nodes:num->ht_local->bool`;`ks:int64 list`] THEN
      ASM_REWRITE_TAC[ht_gstore;ht_dictionary;ht_gmasks;HT_STORAGE;ht_heads] THEN
      UNDISCH_TAC `(nodes:num->ht_local->bool) (val(read RAX s13)) t` THEN
      ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_sub s (word 8):int64 = word_add (word_sub s (word 16)) (word 8)`]) THEN
  MONOTONE_MAYCHANGE_TAC];
    ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN
  SUBGOAL_THEN `val(word(SUC(LENGTH(ks:int64 list))):int64) = SUC(LENGTH ks)`
    ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `read RAX s9 = word(SUC(LENGTH(ks:int64 list)))` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X86_STEPS_TAC HT_LINTERN_EXEC [10;11;12] THEN HT_PAIR_STACK_TAC THEN
  SUBGOAL_THEN `~(SUC(LENGTH(ks:int64 list)) < LENGTH ks \/
        val(word_sub (word(SUC(LENGTH ks))) (word(LENGTH ks)):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_EQ_0;WORD_SUB_EQ_0;GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  X86_STEPS_TAC HT_LINTERN_EXEC [13;14;15;16] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_goutput] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
     [`ht_add_graph (nodes:num->ht_local->bool) (SUC(LENGTH(ks:int64 list))) t`;
      `CONS (k:int64) ks`] THEN
    ASM_REWRITE_TAC[ht_gstore;ht_dictionary;ht_gmasks;HT_STORAGE;ht_heads;LENGTH] THEN
    REWRITE_TAC[ht_add_graph] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE
    `word_sub s (word 8):int64 = word_add (word_sub s (word 16)) (word 8)`]) THEN
  MONOTONE_MAYCHANGE_TAC] THEN
  SUBGOAL_THEN `i <= LENGTH(ks:int64 list)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ht_lkey named types`;`nodes:num->ht_local->bool`;
      `ks:int64 list`;`i:num`;`x:ht_local`] HT_GRAPH_BOUND) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    FIRST_X_ASSUM (fun th -> MATCH_MP_TAC(MP (SPEC `i:num` th)
      (ASSUME `i <= LENGTH(ks:int64 list)`))) THEN ASM_REWRITE_TAC[]]);;

(* Original projection store, using all 32 bits for free variables. *)
let ht_lmasks = new_definition
 `ht_lmasks named nodes n masks s <=>
    !i. i <= n ==> !x. nodes i x ==>
       read (memory :> bytes32 (word_add masks (word(4*i)))) s =
       ht_free_mask (ht_named_id named) x`;;

let ht_lstore = new_definition
 `ht_lstore named types nodes ks p cap base tbl masks s <=>
    ht_graph (ht_lkey named types) nodes ks /\
    read (memory :> bytes64 p) s = base /\
    read (memory :> bytes64 (word_add p (word 8))) s = word(LENGTH ks) /\
    read (memory :> bytes64 (word_add p (word 16))) s = word cap /\
    read (memory :> bytes64 (word_add p (word 24))) s = tbl /\
    read (memory :> bytes64 (word_add p (word 32))) s = masks /\
    ht_dictionary (ht_near cap) cap base tbl (2 EXP 28) ks s /\
    ht_lmasks named nodes (LENGTH ks) masks s`;;

let ht_loutput = new_definition
 `ht_loutput named types nodes t p cap base tbl masks s <=>
    read RAX s = word 0 \/
    ?ns ks. ht_lstore named types ns ks p cap base tbl masks s /\
            ns (val(read RAX s)) t /\ (!j u. nodes j u ==> ns j u)`;;

let ht_lintern_spec =
 `!named types nodes ks p cap base tbl masks t k flag pc stack ra.
    ht_codes named /\ ht_codes types /\
    ht_lkey named types nodes k t /\
    word_zx (flag:int64) = ht_free_mask (ht_named_id named) t /\
    cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(p,40);(masks,4*(cap+1))]
                            [(base,16*cap);(tbl,8*(2 EXP 28))] /\
    nonoverlapping (p,40) (masks,4*(cap+1)) /\
    nonoverlapping (word pc,LENGTH ht_lintern_mc) (word_sub stack (word 16),16) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_lintern_mc);(word_sub stack (word 16),24)]
                 [(p,40);(masks,4*(cap+1));(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_lintern_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [p;k;flag] s /\
           ht_lstore named types nodes ks p cap base tbl masks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           read RDI s = p /\ ht_loutput named types nodes t p cap base tbl masks s)
      (MAYCHANGE [RIP;RSP;RDI;RSI;RAX;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add p (word 8))] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 16),16);
                  memory :> bytes(masks,4*(cap+1));
                  memory :> bytes(tbl,8*(2 EXP 28));memory :> bytes(base,16*cap)])`;;


let ht_gintern_instance hash mask =
  SPECL (hash::mask::fst(strip_forall ht_lintern_spec)) HT_GINTERN;;

let HT_LINTERN = prove
 (ht_lintern_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let rule = ht_gintern_instance `ht_near cap` `ht_free_mask (ht_named_id named)` in
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC (rand(rator(rand(concl rule)))) THEN CONJ_TAC THENL
   [X_GEN_TAC `s:x86state` THEN BETA_TAC THEN REWRITE_TAC[ht_goutput;ht_loutput] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM (DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
       (X_CHOOSE_THEN `ns:num->ht_local->bool` (X_CHOOSE_THEN `ws:int64 list`
         (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`ns:num->ht_local->bool`;`ws:int64 list`] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM (MP_TAC o check (fun th -> fst(strip_comb(concl th)) = `ht_gstore`)) THEN
      REWRITE_TAC[ht_gstore;ht_gmasks;ht_lstore;ht_lmasks];
      ASM_MESON_TAC[ht_add_graph]];
    REWRITE_TAC[ht_lstore;ht_lmasks] THEN
    MATCH_MP_TAC (REWRITE_RULE[ht_gstore;ht_gmasks] rule) THEN ASM_REWRITE_TAC[]]);;
