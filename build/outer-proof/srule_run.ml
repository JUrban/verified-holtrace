(* The assembled validator consumes decoded pairs, a staged candidate
   and a parent. On success it establishes the S reference rule. *)
needs "../outer-proof/srule.ml";;

let ht_srule_spec =
 `!pc stack ctx slots cache wire base masks nodes named types p il roots tms cells ends i n u v x y
   ps tb ra db j a l h q f.
    i < 2 EXP 64 /\ n < 2 EXP 64 /\ u < 2 EXP 64 /\ x < 2 EXP 64 /\
    v < 2 EXP 61 /\ y < 2 EXP 61 /\ 2 * LENGTH ps < 2 EXP 64 /\
    ht_pair_slots tms ps il /\ ht_get db j a l /\
    ht_cv_list roots (ht_cell cells u) (ht_cell cells v) (ht_local_list a) /\
    ht_cv_list roots (ht_cell cells x) (ht_cell cells y) (ht_local_list h) /\
    roots (ht_cell cells v) (ht_localize l []) /\ roots (ht_cell cells y) (ht_localize q []) ==>
    ensures x86
     (\s. ht_sr_site pc stack ctx slots cache wire base masks nodes named types p il roots
            tms cells ends i n u v x y s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = ctx /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 32))) s = tb /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = wire /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\
          read (memory :> bytes64 (word_add ctx (word 288))) s = p /\
          read (memory :> bytes64 (word_add ctx (word 304))) s = word(2*LENGTH ps) /\
          ht_arena p (REVERSE (MAP word (ht_pair_ids ps))) s /\
          ht_weave_list slots cache (read memory s) (ht_hcodes f h) (ht_cell cells x) (ht_cell cells y) /\
          (ht_bool_run (LENGTH (ht_hcodes f h)) tb slots (read memory s) (ht_cell cells x)
             ==> ALL (\t. ht_wt t /\ typeof t = Bool) h) /\
          (ht_flat_type tb slots (ht_cell cells y) (read memory s) = word 0 ==> ht_wt q /\ typeof q = Bool))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_set_step (HInst j il) db (h,q)))
     (ht_sr_post stack p il)`;;

let ht_sr_here env post =
  let h = MATCH_MP HT_SR_KEEP (CONJ env post) in
  ASSUME_TAC h THEN ASSUME_TAC post THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_sr_post;ht_claim_regs] post) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_sr_fields] (MATCH_MP HT_SR_VIEW h));;

let ht_sr_ro = SPECL [`stack:int64`;`p:int64`;`il:(term#term)list`] HT_SR_RO;;

let HT_SR_RA = prove
 (`!stack p il s t. read memory t = read memory s /\ ht_claim_regs s t ==>
    ht_sr_post stack p il s t /\ read RBX t = read RBX s /\
    read (memory :> bytes64 stack) t = read (memory :> bytes64 stack) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP (SPEC_ALL HT_SR_RO) th) THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[ht_claim_regs] th)) THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

let HT_SRULE = prove
 (ht_srule_spec,
  let env = ASSUME ht_sr_site_tm in
  let st = `ht_sr_post stack p il s t`
  and sb = `ht_sr_post stack p il s b`
  and sc = `ht_sr_post stack p il s c` in
  let done_ = MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_sr_fields] (MATCH_MP HT_SR_INITIAL
     (CONJ env (REFL `read memory s`)))) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`slots:int64`;`cache:int64`;`wire:int64`;
    `tb:int64`;`p:int64`;`LENGTH(ps:(num#num)list)`;`cells:int64`;`ends:int64`;
    `n:num`;`x:num`;`y:num`;`ra:int64`;`read memory s`;`ht_hcodes f h`] HT_SGUARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP (SPECL [`stack:int64`;`p:int64`;`il:(term#term)list`] HT_SR_RA) th) THEN
    ASSUME_TAC(CONJUNCT1 th) THEN
    STRIP_ASSUME_TAC(MATCH_MP HT_SR_INITIAL (CONJ env (CONJUNCT1 th))))) THENL
   [done_;ALL_TAC] THEN
  MP_TAC(SPECL ([`pc+185`] @ tl ht_sb_args @ [`p:int64`;`ps:(num#num)list`;
     `il:(term#term)list`;`stack:int64`;`ra:int64`]) HT_SBIND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ht_arena p (REVERSE (MAP word (ht_pair_ids ps))) s` THEN
    ASM_REWRITE_TAC[ht_arena;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `b:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun th ->
    ht_sr_here env (MATCH_MP HT_SR_JOIN (CONJ (ASSUME st)
       (MATCH_MP (SPECL [`stack:int64`;`p:int64`;`il:(term#term)list`] HT_SR_BIND) th))))) THENL
   [done_;ALL_TAC] THEN
  MP_TAC(SPECL [`pc+281`;`ctx:int64`;`cells:int64`;`ends:int64`;`base:int64`;`masks:int64`;
    `i:num`;`n:num`;`u:num`;`v:num`;`x:num`;`y:num`] HT_SRANGES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ARITH_RULE `(pc+185)+96 = pc+281`];ALL_TAC] THEN
  X_GEN_TAC `c:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun th ->
    let keep = MATCH_MP HT_SRANGES_KEEP th in
    STRIP_ASSUME_TAC keep THEN
    ht_sr_here env (MATCH_MP HT_SR_JOIN (CONJ (ASSUME sb)
       (MATCH_MP ht_sr_ro (CONJ (CONJUNCT1 keep) (CONJUNCT1(CONJUNCT2 keep)))))))) THEN
  MP_TAC(SPECL (ht_sr_site_args @ [`c:x86state`]) HT_SR_ATTACH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_sc_args;ht_act_extra;ht_act_count;ht_act_param];DISCH_TAC] THEN
  MP_TAC(SPECL ([`pc+359`] @ [`stack:int64`;`ctx:int64`;`slots:int64`;`cache:int64`;`base:int64`;
    `masks:int64`;`nodes:num->ht_local->bool`;`named:num->term->bool`;`types:num->type->bool`;
    `p:int64`;`il:(term#term)list`;`roots:int64->ht_local->bool`] @
    [`ht_cell cells u`;`ht_cell cells x`;`ht_cell cells v`;`ht_cell cells y`;`ra:int64`;
     `db:(term list#term)list`;`j:num`;`a:term list`;`l:term`;`h:term list`;`q:term`;
     `f:ht_local->int64`]) HT_SCLAIM_STEP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE;ARITH_RULE `(pc+281)+78 = pc+359`];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun th ->
    ASSUME_TAC(MATCH_MP HT_SR_JOIN (CONJ (ASSUME sc)
      (MATCH_MP (SPECL [`stack:int64`;`p:int64`;`il:(term#term)list`] HT_SR_CLAIM) th))))) THEN
  done_);;

let HT_SRULE_LENGTH = prove
 (`LENGTH ht_srule_mc = 810`,
  REWRITE_TAC[ht_srule_mc;ht_sguard_mc;LENGTH_APPEND;fst HT_SETOPEN_EXEC;fst HT_UNIQUE_EXEC;
    fst HT_SOPEN_EXEC;fst HT_SBIND_EXEC;fst HT_SRANGES_EXEC;prove (`LENGTH ht_sclaim_mc = 451`, REWRITE_TAC[ht_sclaim_mc;LENGTH] THEN ARITH_TAC)] THEN ARITH_TAC);;

let ht_check_srule file =
  let th = REWRITE_CONV[ht_srule_mc;ht_sguard_mc;ht_setopen_mc;ht_unique_mc;ht_sopen_mc;
                         ht_sbind_mc;ht_sranges_mc;ht_sclaim_mc;APPEND] `ht_srule_mc` in
  let bytes = map (dest_small_numeral o rand) (dest_list(rhs(concl th))) in
  let ic = open_in_bin file in
  if in_channel_length ic <> length bytes then failwith "S validator length";
  List.iteri (fun i b -> if input_byte ic <> b then
    failwith ("mismatched S validator byte " ^ string_of_int i)) bytes;
  close_in ic;;
