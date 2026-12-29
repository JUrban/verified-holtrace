(* The definition and its optional claim share a single reference
   followed by either a byte-for-byte name or the end of the record. *)
needs "../outer-proof/opaque_call.ml";;

let HT_OX_DECODE = prove
 (`!intro pc stack ctx a bs tbl n.
    LENGTH bs < 2 EXP 64 - 1 /\ n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 24),24))
        [(word pc,3578);(a,LENGTH bs);(tbl,512)] ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc + (if intro then 422 else 607)) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s)
     (\s. read RIP s = word(pc + (if intro then 445 else 626)) /\ read RSP s = stack /\
          (intro ==> read R14 s = word_add a (word(LENGTH bs))) /\
          ht_id_result (ht_decode_slot n (MAP val bs)) s)
     (ht_op_frame stack)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `intro:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THENL [MATCH_MP_TAC HT_OP_INTRO;MATCH_MP_TAC HT_OP_CLAIM] THEN ASM_REWRITE_TAC[]);;

let ht_ox_tail = new_definition
 `ht_ox_tail intro ctx pin a bs b ys s <=>
    (intro ==> read R14 s = word_add a (word(LENGTH bs)) /\
       read (memory :> bytes64 (word_add ctx (word 376))) s = pin /\
       read (memory :> bytes64 pin) s = b /\
       read (memory :> bytes64 (word_add pin (word 8))) s = word(LENGTH ys) /\
       ht_input s a bs /\ ht_input s b ys)`;;

let ht_ox_suffix_spec =
 `!intro pc ctx pin a b n bs ys. LENGTH bs < 2 EXP 64 /\ LENGTH ys < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RBX s = ctx /\
          read RIP s = word(pc + (if intro then 445 else 626)) /\
          ht_id_result (ht_decode_slot n (MAP val bs)) s /\ ht_ox_tail intro ctx pin a bs b ys s)
     (\s. read RIP s = word(pc+737) \/
          read RIP s = word(pc + (if intro then 502 else 631)) /\ (intro ==> read R15 s = pin) /\
          ?i. read RAX s = word i /\
              ht_decode_slot n (MAP val bs) = SOME(i,if intro then MAP val ys else []))
     ht_og_saved`;;

let HT_OX_SUFFIX = prove
 (ht_ox_suffix_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_ox_tail] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN BOOL_CASES_TAC `intro:bool` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`pc:num`;`ctx:int64`;`pin:int64`;`a:int64`;`b:int64`;`n:num`;
      `bs:byte list`;`ys:byte list`] HT_ON_SUFFIX);
    MP_TAC(SPECL [`pc:num`;`n:num`;`bs:byte list`] HT_OP_SINGLE)] THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]));;

let HT_OX_AFTER = prove
 (`!stack s t u. ht_oc_saved stack s t /\ ht_oc_saved stack t u ==> ht_oc_saved stack s u`,
  REWRITE_TAC[ht_oc_saved;ht_claim_regs;ht_protected] THEN MESON_TAC[]);;

let HT_OX_BEFORE = prove
 (`!stack s t. ht_og_saved s t ==> ht_oc_saved stack s t`,
  REWRITE_TAC[ht_og_saved;ht_oc_saved;ht_protected;READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

let HT_OX_SMALL = prove
 (`!stack s t. ht_op_frame stack s t ==> ht_oc_saved stack s t`,
  REWRITE_TAC[ht_op_frame;ht_oc_saved;ht_oc_area;ht_claim_regs] THEN HT_PROTECT_TAC);;

let HT_OX_ADVANCE = prove
 (`!intro pc entry stack ctx pin nb tb mb ptr ws names types nodes tms s t.
    ht_oc_ready intro pc entry stack ctx pin nb tb mb ptr ws names types nodes tms s /\
    ht_oc_saved stack s t ==>
    ht_oc_ready intro pc entry stack ctx pin nb tb mb ptr ws names types nodes tms t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_oc_ready;ht_oc_saved] THEN STRIP_TAC THEN
  UNDISCH_THEN `word entry:int64 = word_sub (word pc) (word 8494)` (fun h ->
    CONJ_TAC THENL [ACCEPT_TAC h;ALL_TAC]) THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN REWRITE_TAC[ht_protected] THEN ASM_MESON_TAC[]);;

let ht_ox_source = new_definition
 `ht_ox_source intro pc stack ctx pin a bs b ys tbl n s <=>
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH ys < 2 EXP 64 /\ n < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 24),24))
        [(word pc,3578);(a,LENGTH bs);(tbl,512)] /\
    read (memory :> bytes64 (word_add ctx (word 128))) s = word n /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
    ht_digits tbl s /\ ht_shorts tbl s /\
    (!u. ht_protected [(ht_oc_area stack,3146120)] s u ==>
       bytes_loaded u (word pc) ht_opaquegate_mc /\ ht_input u a bs /\
       (intro ==> read (memory :> bytes64 (word_add ctx (word 376))) u = pin /\
        read (memory :> bytes64 pin) u = b /\
        read (memory :> bytes64 (word_add pin (word 8))) u = word(LENGTH ys) /\ ht_input u b ys))`;;

let ht_ox_read_spec =
 `!intro pc stack ctx pin a bs b ys tbl n.
    ensures x86
     (\s. ht_ox_source intro pc stack ctx pin a bs b ys tbl n s /\
          read RIP s = word(pc + (if intro then 422 else 607)) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs))
     (\s. read RSP s = stack /\
          (read RIP s = word(pc+737) \/
           read RIP s = word(pc + (if intro then 502 else 631)) /\ (intro ==> read R15 s = pin) /\
           ?i. read RAX s = word i /\
               ht_decode_slot n (MAP val bs) = SOME(i,if intro then MAP val ys else [])))
     (ht_oc_saved stack)`;;

let HT_OX_READ = prove
 (ht_ox_read_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_ox_source] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o SPEC `s:x86state`) THEN ANTS_TAC THENL [REWRITE_TAC[ht_protected];STRIP_TAC] THEN
  MP_TAC(SPECL [`intro:bool`;`pc:num`;`stack:int64`;`ctx:int64`;`a:int64`;`bs:byte list`;`tbl:int64`;
    `n:num`] HT_OX_DECODE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ASSUME_TAC o MATCH_MP HT_OX_SMALL)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_oc_saved;ht_claim_regs](ASSUME `ht_oc_saved stack s t`)) THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `t:x86state`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [`intro:bool`;`pc:num`;`ctx:int64`;`pin:int64`;`a:int64`;`b:int64`;`n:num`;
      `bs:byte list`;`ys:byte list`] HT_OX_SUFFIX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_ox_tail] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_og_saved] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_og_saved`)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_OX_AFTER THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_OX_BEFORE THEN ASM_REWRITE_TAC[]);;

let ht_ox_match_spec =
 `!intro pc entry stack ctx pin nb tb mb ptr ws names types nodes tms a bs b ys tbl goal.
    MAP val ws = ht_expected_term goal ==>
    ensures x86
     (\s. ht_oc_ready intro pc entry stack ctx pin nb tb mb ptr ws names types nodes tms s /\
          ht_ox_source intro pc stack ctx pin a bs b ys tbl (LENGTH tms) s /\
          read RIP s = word(pc + (if intro then 422 else 607)) /\
          read RSP s = stack /\ read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs))
     (\s. read RSP s = stack /\
          (read RIP s = word(pc+737) \/
           read RIP s = word(pc + (if intro then 523 else 655)) /\
           ?i. read R14 s = word i /\ ht_slot tms i goal /\
               ht_decode_slot (LENGTH tms) (MAP val bs) = SOME(i,if intro then MAP val ys else [])))
     (ht_oc_saved stack)`;;

let HT_OX_MATCH = prove
 (ht_ox_match_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`intro:bool`;`pc:num`;`stack:int64`;`ctx:int64`;`pin:int64`;`a:int64`;
    `bs:byte list`;`b:int64`;`ys:byte list`;`tbl:int64`;`LENGTH(tms:term list)`] HT_OX_READ) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OP_TERM) THEN
  MP_TAC(SPECL [`intro:bool`;`pc:num`;`entry:num`;`stack:int64`;`ctx:int64`;`pin:int64`;
    `nb:int64`;`tb:int64`;`mb:int64`;`ptr:int64`;`ws:int16 list`;`names:num->string->bool`;
    `types:num->type->bool`;`nodes:num->term->bool`;`tms:term list`;`i:num`;`goal:term`] HT_OC_COMPARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [STRIP_ASSUME_TAC(REWRITE_RULE[ht_oc_saved;ht_claim_regs](ASSUME `ht_oc_saved stack s t`)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OX_ADVANCE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THENL [ALL_TAC;CONJ_TAC THENL
   [DISJ2_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];ALL_TAC]] THEN
  MATCH_MP_TAC HT_OX_AFTER THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;
