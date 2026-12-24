(* The instruction loop accumulates mask bits in the opposite order
   to the recursive definition. Pair order is unchanged. *)
needs "../outer-proof/sbind_step.ml";;

let ht_sb_args =
 [`pc:num`;`wire:int64`;`slots:int64`;`cache:int64`;`named:num->term->bool`;
  `types:num->type->bool`;`nodes:num->ht_local->bool`;`tms:term list`];;

let ht_sb_loop_spec =
 `!il pc wire slots cache named types nodes tms p mask.
    ensures x86
     (\s. ht_sb_site pc wire slots cache named types nodes tms p (LENGTH il) s /\
          ht_sb_input tms p il s /\
          read RIP s = word(pc+9) /\ read R8 s = word_zx (mask:int32) /\
          read RDI s = wire /\ read RSI s = slots /\ read R9 s = cache /\
          read R10 s = p /\ read R11 s = word(LENGTH il))
     (\s. read RIP s = word(pc+93) \/
          read RIP s = word(pc+96) /\
          read R8 s = word_zx (word_or mask (ht_smask (ht_named_id named) il)) /\
          ALL (\q. ht_replacement (SND q) (FST q)) il /\
          ht_sm_pairs nodes (read memory s) p il)
     (ht_sb_post p (LENGTH il))`;;

let HT_SB_LOOP = prove
 (ht_sb_loop_spec,
  let run = REPEAT GEN_TAC THEN REWRITE_TAC[ensures;LENGTH;ht_sm_pairs;ht_smask;ALL;ht_sb_input] THEN
    X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SB_SITE) in
  LIST_INDUCT_TAC THENL
   [run THEN HT_CHAIN_TAC(SPECL [`pc:num`;`word_zx (mask:int32):int64`] HT_SB_EMPTY) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (STRIP_ASSUME_TAC o MATCH_MP HT_SB_READ_KEEP)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[WORD_OR_0] THEN
    MATCH_MP_TAC HT_SB_RO_POST THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM (LABEL_TAC "ih") THEN run] THEN
  let site = ASSUME `ht_sb_site pc wire slots cache named types nodes tms p
      (SUC(LENGTH(t:(term#term)list))) s` in
  let sep,room = match CONJUNCTS(REWRITE_RULE[ht_sb_site] site) with
    | [a;b;c] -> a,b | _ -> failwith "binding" in
  ASSUME_TAC room THEN
  ASSUME_TAC(REWRITE_RULE[MULT_CLAUSES] (CONJUNCT1(MATCH_MP HT_SB_SPLIT sep))) THEN
  MP_TAC(SPECL (ht_sb_args @ [`p:int64`;`LENGTH(t:(term#term)list)`;`mask:int32`;
    `i:num`;`j:num`;`h:term#term`]) HT_SB_HEAD_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  let head = ASSUME `ht_sb_post p 1 s u` in
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ht_sb_post p 1 s u` THEN REWRITE_TAC[ht_sb_post;ht_protected;ALL] THEN
    MESON_TAC[HT_SB_SPLIT];ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP HT_SB_ADVANCE (CONJ site head)) THEN
  FIRST_ASSUM(fun h -> ASSUME_TAC(MATCH_MP HT_SB_UNREAD (CONJ room (CONJ head h)))) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_sb_post;ht_sb_regs] head) THEN
  REMOVE_THEN "ih" (fun ih -> HT_CHAIN_TAC (SPECL (ht_sb_args @ [`word_add p (word 16):int64`;
    `word_or mask (ht_ref_mask (ht_named_id named) (HFree(SND(h:term#term))))`]) ih)) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  let suffix = ASSUME `ht_sb_post (word_add p (word 16)) (LENGTH(t:(term#term)list)) u z` in
  ASSUME_TAC(MATCH_MP HT_SB_JOIN (CONJ (ASSUME `ht_sb_post p 1 s u`) suffix)) THEN
  STRIP_ASSUME_TAC(MATCH_MP HT_SB_HEAD
    (CONJ (ASSUME `16*SUC(LENGTH(t:(term#term)list)) <= 2 EXP 64`) suffix)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[WORD_OR_ASSOC]);;

let HT_SB_STABLE = prove
 (`!pc wire slots cache named types nodes tms p n s u.
    ht_sb_site pc wire slots cache named types nodes tms p n s /\
    ht_sb_post p n s u ==> bytes_loaded u (word pc) ht_sbind_mc`,
  REWRITE_TAC[ht_sb_site;ht_sb_post] THEN MESON_TAC[]);;

let HT_SB_STAY = prove
 (`!pc wire slots cache named types nodes tms p il s u.
    ht_sb_site pc wire slots cache named types nodes tms p (LENGTH il) s /\
    ht_sb_input tms p il s /\ read memory u = read memory s ==>
    ht_sb_site pc wire slots cache named types nodes tms p (LENGTH il) u /\ ht_sb_input tms p il u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_sb_site;ht_protected;READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  TRY (ASM_MESON_TAC[] THEN NO_TAC) THEN MATCH_MP_TAC HT_SB_INPUT_KEEP THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[ht_same_words;READ_COMPONENT_COMPOSE]);;

let HT_SB_RA = prove
 (`!s u p n stack. nonoverlapping (stack,8) (p,16*n) /\ ht_sb_post p n s u ==>
    read (memory :> bytes64 stack) u = read (memory :> bytes64 stack) s`,
  REWRITE_TAC[ht_sb_post;ht_protected;ALL] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`stack:int64`;`8`]) THEN
  ASM_SIMP_TAC[bytes64;READ_COMPONENT_COMPOSE]);;

let ht_sb_frame = new_definition
 `ht_sb_frame p n s u <=> ht_claim_regs s u /\ ht_protected [(p,16*n)] s u`;;

let HT_SB_FRAME = prove
 (`!s t u p n. ht_sb_post p n s t /\ ht_sm_return_frame t u ==> ht_sb_frame p n s u`,
  SUBGOAL_THEN `!s t. ht_sm_return_frame s t ==> ht_claim_regs s t /\ read memory t = read memory s`
    MP_TAC THENL [REWRITE_TAC[ht_sm_return_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC;ALL_TAC] THEN
  REWRITE_TAC[ht_sb_post;ht_sb_regs;ht_sb_frame;ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
  MESON_TAC[]);;

let ht_sbind_spec =
 `!pc wire slots cache named types nodes tms p ps il stack ra.
    ht_pair_slots tms ps il /\ nonoverlapping (stack,8) (p,16*LENGTH il) ==>
    ensures x86
     (\s. ht_sb_site pc wire slots cache named types nodes tms p (LENGTH il) s /\
          ht_arena p (REVERSE (MAP word (ht_pair_ids ps))) s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = wire /\ read RSI s = slots /\ read R9 s = cache /\
          read RDX s = p /\ read RCX s = word(LENGTH ps))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 \/
          read RIP s = word(pc+96) /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDX s = p /\ read RCX s = word(LENGTH il) /\ read R9 s = cache /\
          read R8 s = word_zx (ht_smask (ht_named_id named) il) /\
          ALL (\q. ht_replacement (SND q) (FST q)) il /\
          ht_sm_pairs nodes (read memory s) p il)
     (ht_sb_frame p (LENGTH il))`;;

let HT_SBIND = prove
 (ht_sbind_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_SB_INPUT) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  let site = ASSUME `ht_sb_site pc wire slots cache named types nodes tms p (LENGTH(il:(term#term)list)) s` in
  ASSUME_TAC (CONJUNCT1(MATCH_MP HT_SB_SITE site)) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`p:int64`;`word(LENGTH(ps:(num#num)list)):int64`] HT_SB_OPEN) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_SB_OPEN_KEEP)) THEN
  let keep = ASSUME `ht_sb_regs s u` in
  let same = ASSUME `read memory u = read memory s` in
  let input = ASSUME `ht_sb_input tms p il s` in
  STRIP_ASSUME_TAC (MATCH_MP HT_SB_STAY (CONJ site (CONJ input same))) THEN
  HT_CHAIN_TAC(SPECL ([`il:(term#term)list`] @ ht_sb_args @ [`p:int64`;`word 0:int32`]) HT_SB_LOOP) THENL
   [STRIP_ASSUME_TAC(REWRITE_RULE[ht_sb_regs] keep) THEN
    UNDISCH_THEN `LENGTH(il:(term#term)list) = LENGTH(ps:(num#num)list)` (fun th -> ASM_REWRITE_TAC[WORD_ZX_0;GSYM th]);
    ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (fun h ->
    let post = MATCH_MP HT_SB_SKIP (CONJ keep (CONJ same h)) in
    ASSUME_TAC post THEN ASSUME_TAC (MATCH_MP HT_SB_STABLE (CONJ site post)) THEN
    ASSUME_TAC (MATCH_MP HT_SB_RA (CONJ
      (ASSUME `nonoverlapping (stack:int64,8) (p:int64,16*LENGTH(il:(term#term)list))`) post)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_sb_post;ht_sb_regs] post))) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_SB_BAD) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_SB_FRAME THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[ht_sb_frame;WORD_OR_0]]);;
