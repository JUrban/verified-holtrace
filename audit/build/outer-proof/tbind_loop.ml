(* A successful T binding loop established every source tag, even
   if an earlier slot with the same variable shadows that entry. *)
needs "../outer-proof/tbind_step.ml";;

let ht_tb_args =
 [`pc:num`;`tb:int64`;`slots:int64`;`types:num->type->bool`;`tys:type list`];;

let ht_tb_loop_spec =
 `!il pc tb slots types tys p.
    ensures x86
     (\s. ht_tb_site pc tb slots types tys p (LENGTH il) s /\
          ht_tb_input tys p il s /\
          read RIP s = word(pc+6) /\
          read RDI s = tb /\ read RSI s = slots /\
          read R10 s = p /\ read R11 s = word(LENGTH il))
     (\s. read RIP s = word(pc+66) \/
          read RIP s = word(pc+69) /\
          ALL (\q. ht_typevar (SND q)) il /\
          ht_tm_pairs types (read memory s) p il)
     (ht_sb_post p (LENGTH il))`;;

let HT_TB_LOOP = prove
 (ht_tb_loop_spec,
  let run = REPEAT GEN_TAC THEN REWRITE_TAC[ensures;LENGTH;ht_tm_pairs;ALL;ht_tb_input] THEN
    X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TB_SITE) in
  LIST_INDUCT_TAC THENL
   [run THEN HT_CHAIN_TAC(SPECL [`pc:num`;`read R8 s`] HT_TB_EMPTY) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (STRIP_ASSUME_TAC o MATCH_MP HT_SB_READ_KEEP)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_SB_RO_POST THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM (LABEL_TAC "ih") THEN run] THEN
  let site = ASSUME `ht_tb_site pc tb slots types tys p
      (SUC(LENGTH(t:(type#type)list))) s` in
  let sep,room = match CONJUNCTS(REWRITE_RULE[ht_tb_site] site) with
    | [a;b;c] -> a,b | _ -> failwith "binding" in
  ASSUME_TAC room THEN
  ASSUME_TAC(REWRITE_RULE[MULT_CLAUSES] (CONJUNCT1(MATCH_MP HT_SB_SPLIT sep))) THEN
  MP_TAC(SPECL (ht_tb_args @ [`p:int64`;`LENGTH(t:(type#type)list)`;
    `i:num`;`j:num`;`h:type#type`]) HT_TB_HEAD_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  let head = ASSUME `ht_sb_post p 1 s u` in
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ht_sb_post p 1 s u` THEN REWRITE_TAC[ht_sb_post;ht_protected;ALL] THEN
    MESON_TAC[HT_SB_SPLIT];ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP HT_TB_ADVANCE (CONJ site head)) THEN
  FIRST_ASSUM(fun h -> ASSUME_TAC(MATCH_MP HT_TB_UNREAD (CONJ room (CONJ head h)))) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_sb_post;ht_sb_regs] head) THEN
  REMOVE_THEN "ih" (fun ih -> HT_CHAIN_TAC (SPECL (ht_tb_args @ [`word_add p (word 16):int64`]) ih)) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  let suffix = ASSUME `ht_sb_post (word_add p (word 16)) (LENGTH(t:(type#type)list)) u z` in
  ASSUME_TAC(MATCH_MP HT_SB_JOIN (CONJ (ASSUME `ht_sb_post p 1 s u`) suffix)) THEN
  STRIP_ASSUME_TAC(MATCH_MP HT_SB_HEAD
    (CONJ (ASSUME `16*SUC(LENGTH(t:(type#type)list)) <= 2 EXP 64`) suffix)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]);;

let HT_TB_STABLE = prove
 (`!pc tb slots types tys p n s u.
    ht_tb_site pc tb slots types tys p n s /\
    ht_sb_post p n s u ==> bytes_loaded u (word pc) ht_tbind_mc`,
  REWRITE_TAC[ht_tb_site;ht_sb_post] THEN MESON_TAC[]);;

let HT_TB_STAY = prove
 (`!pc tb slots types tys p il s u.
    ht_tb_site pc tb slots types tys p (LENGTH il) s /\
    ht_tb_input tys p il s /\ read memory u = read memory s ==>
    ht_tb_site pc tb slots types tys p (LENGTH il) u /\ ht_tb_input tys p il u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tb_site;ht_protected;READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  TRY (ASM_MESON_TAC[] THEN NO_TAC) THEN MATCH_MP_TAC HT_TB_INPUT_KEEP THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[ht_same_words;READ_COMPONENT_COMPOSE]);;

let ht_tbind_spec =
 `!pc tb slots types tys p ps il stack ra.
    ht_pair_slots tys ps il /\ nonoverlapping (stack,8) (p,16*LENGTH il) ==>
    ensures x86
     (\s. ht_tb_site pc tb slots types tys p (LENGTH il) s /\
          ht_arena p (REVERSE (MAP word (ht_pair_ids ps))) s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = tb /\ read RSI s = slots /\
          read RDX s = p /\ read RCX s = word(LENGTH ps))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 \/
          read RIP s = word(pc+69) /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDX s = p /\ read RCX s = word(LENGTH il) /\
          read RDI s = tb /\
          ALL (\q. ht_typevar (SND q)) il /\
          ht_tm_pairs types (read memory s) p il)
     (ht_sb_frame p (LENGTH il))`;;

let HT_TBIND = prove
 (ht_tbind_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_TB_INPUT) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  let site = ASSUME `ht_tb_site pc tb slots types tys p (LENGTH(il:(type#type)list)) s` in
  ASSUME_TAC (CONJUNCT1(MATCH_MP HT_TB_SITE site)) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`p:int64`;`word(LENGTH(ps:(num#num)list)):int64`] HT_TB_OPEN) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_SB_OPEN_KEEP)) THEN
  let keep = ASSUME `ht_sb_regs s u` in
  let same = ASSUME `read memory u = read memory s` in
  let input = ASSUME `ht_tb_input tys p il s` in
  STRIP_ASSUME_TAC (MATCH_MP HT_TB_STAY (CONJ site (CONJ input same))) THEN
  HT_CHAIN_TAC(SPECL ([`il:(type#type)list`] @ ht_tb_args @ [`p:int64`]) HT_TB_LOOP) THENL
   [STRIP_ASSUME_TAC(REWRITE_RULE[ht_sb_regs] keep) THEN
    UNDISCH_THEN `LENGTH(il:(type#type)list) = LENGTH(ps:(num#num)list)` (fun th -> ASM_REWRITE_TAC[GSYM th]);
    ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (fun h ->
    let post = MATCH_MP HT_SB_SKIP (CONJ keep (CONJ same h)) in
    ASSUME_TAC post THEN ASSUME_TAC (MATCH_MP HT_TB_STABLE (CONJ site post)) THEN
    ASSUME_TAC (MATCH_MP HT_SB_RA (CONJ
      (ASSUME `nonoverlapping (stack:int64,8) (p:int64,16*LENGTH(il:(type#type)list))`) post)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_sb_post;ht_sb_regs] post))) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_TB_BAD) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_SB_FRAME THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[ht_sb_frame]]);;
