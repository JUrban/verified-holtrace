(* The definition theorem has no hypotheses. Publication appends
   exactly one term slot and one boundary before clearing the flag. *)
needs "../outer-proof/opaque_insert.ml";;

let ht_fact_mc = define_assert_from_elf "ht_fact_mc" "../fact.o"
  [0x48;0x8b;0x8b;0xb0;0x00;0x00;0x00;0x48;0x3b;0x8b;0xd0;0x00;
   0x00;0x00;0x73;0x42;0x48;0x8b;0xbb;0xc8;0x00;0x00;0x00;0x48;
   0x8b;0x14;0xcf;0x48;0x3b;0x93;0xc0;0x00;0x00;0x00;0x73;0x2e;
   0x48;0x8b;0xb3;0xb8;0x00;0x00;0x00;0x4c;0x89;0x34;0xd6;0x48;
   0xff;0xc2;0x48;0x89;0x54;0xcf;0x08;0x48;0xff;0xc1;0x48;0x89;
   0x8b;0xb0;0x00;0x00;0x00;0x48;0xc7;0x83;0x88;0x01;0x00;0x00;
   0x00;0x00;0x00;0x00;0xb8;0x01;0x00;0x00;0x00;0xc3;0x31;0xc0;
   0xc3];;

let HT_FACT_EXEC = X86_MK_EXEC_RULE ht_fact_mc;;

let ht_ob_space_frame = new_definition
 `ht_ob_space_frame = MAYCHANGE [RIP;RDX;RCX;RDI;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_OB_SPACE_KEEP = prove
 (`!s t. ht_ob_space_frame s t ==> ht_og_saved s t /\ read R14 t = read R14 s`,
  REWRITE_TAC[ht_ob_space_frame;ht_og_saved;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_ob_space_spec =
 `!pc ctx n limit cells ends used room.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_fact_mc /\
          read RIP s = word(pc) /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = n /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 192))) s = room /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 208))) s = limit /\
          ht_boundary ends (val n) s = used)
     (\s. if val n < val limit /\ val used < val room
          then read RIP s = word(pc+43) /\ read RDI s = ends /\ read RSI s = cells /\
               read RDX s = used /\ read RCX s = n
          else read RIP s = word(pc+82))
     ht_ob_space_frame`;;

let HT_OB_SPACE = prove
 (ht_ob_space_spec,
  REWRITE_TAC[ht_ob_space_frame;SOME_FLAGS;ht_boundary] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_FACT_EXEC [1;2] THEN ht_og_branch_tac HT_FACT_EXEC `val(n:int64) < val(limit:int64)` 3 THENL
   [X86_STEPS_TAC HT_FACT_EXEC [4;5;6] THEN ht_og_branch_tac HT_FACT_EXEC `val(used:int64) < val(room:int64)` 7 THENL
     [X86_STEPS_TAC HT_FACT_EXEC [8];ALL_TAC];ALL_TAC] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_ob_store_frame = new_definition
 `ht_ob_store_frame ctx cells ends n used =
    MAYCHANGE [RIP;RAX;RDX;RCX;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (ht_cell cells used);
               memory :> bytes64 (ht_cell ends (SUC n));
               memory :> bytes64 (word_add ctx (word 176));
               memory :> bytes64 (word_add ctx (word 392))]`;;

let ht_ob_store_spec =
 `!pc stack ra ctx cells ends n used i.
    ALLPAIRS nonoverlapping [(ctx,408);(ht_cell cells (val used),8);(ht_cell ends (SUC(val n)),8)]
       [(word pc,85);(stack,8)] /\
    nonoverlapping (ctx,408) (ht_cell cells (val used),8) /\
    nonoverlapping (ctx,408) (ht_cell ends (SUC(val n)),8) /\
    nonoverlapping (ht_cell cells (val used),8) (ht_cell ends (SUC(val n)),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_fact_mc /\
          read RIP s = word(pc+43) /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read RDI s = ends /\ read RSI s = cells /\
          read RDX s = used /\ read RCX s = n /\ read R14 s = word i)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 1 /\
          read (memory :> bytes64 (ht_cell cells (val used))) s = word i /\
          ht_boundary ends (SUC(val n)) s = word(SUC(val used)) /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word(SUC(val n)) /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = word 0)
     (ht_ob_store_frame ctx cells ends (val n) (val used))`;;

let HT_OB_STORE = prove
 (ht_ob_store_spec,
  REWRITE_TAC[ht_ob_store_frame;SOME_FLAGS;ALLPAIRS;ALL;ht_cell;ht_boundary] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_FACT_EXEC (1--8) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `8*n+8 = 8*SUC n`]) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `SUC n = n+1`;WORD_ADD;WORD_VAL]);;

let ht_ob_writes = new_definition
 `ht_ob_writes ctx cells ends n used =
    [(ht_cell cells used,8);(ht_cell ends (SUC n),8);
     (word_add ctx (word 176),8);(word_add ctx (word 392),8)]`;;

let HT_OB_KEEP = prove
 (`!ctx cells ends n used s t. ht_ob_store_frame ctx cells ends n used s t ==>
    ht_claim_regs s t /\ ht_protected (ht_ob_writes ctx cells ends n used) s t`,
  REWRITE_TAC[ht_ob_store_frame;ht_claim_regs;ht_ob_writes;ht_cell] THEN HT_PROTECT_TAC);;

let HT_OB_INTERVAL = prove
 (`!cells used i s. read (memory :> bytes64 (ht_cell cells used)) s = word i ==>
    ht_interval cells used [i] s`,
  REWRITE_TAC[ht_cell;ht_interval;ht_arena;MAP;REVERSE;APPEND;LENGTH] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[ARITH_RULE `i < SUC 0 <=> i = 0`] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ARITH;WORD_ADD_0;EL;HD]);;

let ht_ob_publish_spec =
 `!ctx cells ends used room limit tms db s t i p.
    room <= 2 EXP 61 /\ limit < 2 EXP 61 /\ used < room /\ LENGTH db < limit /\
    nonoverlapping (ctx,408) (cells,8*room) /\ nonoverlapping (ctx,408) (ends,8*(limit+1)) /\
    nonoverlapping (cells,8*room) (ends,8*(limit+1)) /\
    ht_archive cells ends used tms db s /\ ht_slot tms i p /\
    ht_ob_store_frame ctx cells ends (LENGTH db) used s t /\
    read (memory :> bytes64 (ht_cell cells used)) t = word i /\
    ht_boundary ends (SUC(LENGTH db)) t = word(SUC used)
    ==> ht_archive cells ends (SUC used) tms (CONS ([],p) db) t`;;

let HT_OB_PUBLISH = prove
 (ht_ob_publish_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OB_KEEP) THEN
  SUBGOAL_THEN `ht_archive cells ends used tms db t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_ARCHIVE_KEEP THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC HT_PROTECTED_WORDS THEN
    EXISTS_TAC `ht_ob_writes ctx cells ends (LENGTH(db:(term list#term) list)) used` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_ob_writes;ht_cell;ALL] THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`cells:int64`;`ends:int64`;`used:num`;`tms:term list`;
    `db:(term list#term)list`;`t:x86state`;`[i:num]`;`([]:term list,p:term)`] HT_ARCHIVE_PUBLISH) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_slot]) THEN ASM_SIMP_TAC[ht_sequent_ids;MAP;APPEND;ALL;LENGTH;
    ADD_CLAUSES;HT_OB_INTERVAL]);;

let ht_fact_layout = new_definition
 `ht_fact_layout pc stack ctx cells ends room limit <=>
    room <= 2 EXP 61 /\ limit < 2 EXP 61 /\
    nonoverlapping (ctx,408) (cells,8*room) /\ nonoverlapping (ctx,408) (ends,8*(limit+1)) /\
    nonoverlapping (cells,8*room) (ends,8*(limit+1)) /\
    ALLPAIRS nonoverlapping [(ctx,408);(cells,8*room);(ends,8*(limit+1))]
       [(word pc,85);(stack,8)]`;;

let ht_ob_effect = new_definition
 `ht_ob_effect ctx cells ends room limit s t <=>
    ht_claim_regs s t /\
    ht_protected [(word_add ctx (word 176),8);(word_add ctx (word 392),8);
                  (cells,8*room);(ends,8*(limit+1))] s t`;;

let HT_OB_EFFECT = prove
 (`!ctx cells ends n used room limit s t u.
    ht_og_saved s t /\ used < room /\ n < limit /\ ht_ob_store_frame ctx cells ends n used t u ==>
    ht_ob_effect ctx cells ends room limit s u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_og_saved;ht_claim_regs;ht_ob_effect] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs;ht_ob_writes;ht_protected;ALL;ht_cell]
    o MATCH_MP HT_OB_KEEP) THEN
  ASM_REWRITE_TAC[ht_protected;ALL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `read (memory :> bytes(a,n')) t` THEN
  CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]]);;

let HT_OB_REJECT = prove
 (`!ctx cells ends room limit s t u. ht_og_saved s t /\ ht_sm_return_frame t u ==>
    ht_ob_effect ctx cells ends room limit s u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_og_saved;ht_ob_effect;ht_claim_regs] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_claim_regs t u /\ read memory u = read memory t` MP_TAC THENL
   [UNDISCH_TAC `ht_sm_return_frame t u` THEN REWRITE_TAC[ht_sm_return_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC;
    REWRITE_TAC[ht_claim_regs] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE]]);;

let ht_fact_spec =
 `!pc stack ra ctx cells ends used room limit tms db i p.
    ht_fact_layout pc stack ctx cells ends room limit /\ used <= room /\ LENGTH db <= limit /\
    ht_slot tms i p ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_fact_mc /\
          read RIP s = word(pc) /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read R14 s = word i /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word(LENGTH db) /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 192))) s = word room /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 208))) s = word limit /\
          ht_archive cells ends used tms db s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ used < room /\ LENGTH db < limit /\
           read (memory :> bytes64 (word_add ctx (word 176))) s = word(SUC(LENGTH db)) /\
           read (memory :> bytes64 (word_add ctx (word 392))) s = word 0 /\
           ht_archive cells ends (SUC used) tms (CONS ([],p) db) s))
     (ht_ob_effect ctx cells ends room limit)`;;

let HT_FACT_BAD = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_fact_mc /\ read RIP s = word(pc+82) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_sm_return_frame`,
  REWRITE_TAC[ht_sm_return_frame;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  X86_SIM_TAC HT_FACT_EXEC [1;2]);;

let HT_FACT_MACHINE = prove
 (ht_fact_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_fact_layout;ALLPAIRS;ALL] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(db:(term list#term)list)):int64) = LENGTH db /\
    val(word used:int64) = used /\ val(word limit:int64) = limit /\ val(word room:int64) = room`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  let args = [`pc:num`;`stack:int64`;`ra:int64`] in
  let count = `word(LENGTH(db:(term list#term)list)):int64` in
  let stores = [`cells:int64`;`ends:int64`;`word used:int64`] in
  let code = `bytes_loaded s (word pc) ht_fact_mc` in
  HT_CHAIN_TAC(SPECL ([`pc:num`;`ctx:int64`;count;`word limit:int64`]@stores@[`word room:int64`])
     HT_OB_SPACE) THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_archive] o
      check (fun h -> fst(strip_comb(concl h)) = `ht_archive`)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o MATCH_MP HT_OB_SPACE_KEEP)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ht_og_saved;ht_claim_regs](ASSUME `ht_og_saved s t`)) THEN
  SUBGOAL_THEN `bytes_loaded t (word pc) ht_fact_mc /\ read (memory :> bytes64 stack) t = ra`
     STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC code THEN UNDISCH_TAC `read (memory :> bytes64 stack) s = ra` THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN STRIP_TAC THENL
   [ALL_TAC;HT_CHAIN_TAC(SPECL args HT_FACT_BAD) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OB_REJECT THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]] THEN
  STRIP_ASSUME_TAC(ASSUME `LENGTH(db:(term list#term)list) < limit /\ used < room`) THEN
  MP_TAC(SPECL (args@[`ctx:int64`;`cells:int64`;`ends:int64`;count;`word used:int64`;`i:num`]) HT_OB_STORE) THEN
  ASM_REWRITE_TAC[ALLPAIRS;ALL;ht_cell] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_ob_effect ctx cells ends room limit s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_OB_EFFECT THEN MAP_EVERY EXISTS_TAC
      [`LENGTH(db:(term list#term)list)`;`used:num`;`t:x86state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MATCH_MP_TAC HT_OB_PUBLISH THEN
  MAP_EVERY EXISTS_TAC [`ctx:int64`;`room:num`;`limit:num`;`t:x86state`;`i:num`] THEN
  ASM_REWRITE_TAC[ht_cell] THEN MATCH_MP_TAC HT_ARCHIVE_KEEP THEN EXISTS_TAC `s:x86state` THEN
  ASM_REWRITE_TAC[ht_same_words;READ_COMPONENT_COMPOSE]);;

(* Recover the original entry point in the opaque extension driver.
   Both callers use precisely these 85 bytes. *)
let HT_OB_FACT_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_opaquegate_mc ht_fact_mc 655;;

let ht_ob_layout = new_definition
 `ht_ob_layout pc stack ctx cells ends room limit <=>
    room <= 2 EXP 61 /\ limit < 2 EXP 61 /\
    nonoverlapping (ctx,408) (cells,8*room) /\ nonoverlapping (ctx,408) (ends,8*(limit+1)) /\
    nonoverlapping (cells,8*room) (ends,8*(limit+1)) /\
    ALLPAIRS nonoverlapping [(ctx,408);(cells,8*room);(ends,8*(limit+1))]
       [(word pc,3578);(stack,8)]`;;

let ht_ob_commit_spec =
 `!pc stack ra ctx cells ends used room limit tms db i p.
    ht_ob_layout pc stack ctx cells ends room limit /\ used <= room /\ LENGTH db <= limit /\
    ht_slot tms i p ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+655) /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read R14 s = word i /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word(LENGTH db) /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 192))) s = word room /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          read (memory :> bytes64 (word_add ctx (word 208))) s = word limit /\
          ht_archive cells ends used tms db s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ used < room /\ LENGTH db < limit /\
           read (memory :> bytes64 (word_add ctx (word 176))) s = word(SUC(LENGTH db)) /\
           read (memory :> bytes64 (word_add ctx (word 392))) s = word 0 /\
           ht_archive cells ends (SUC used) tms (CONS ([],p) db) s))
     (ht_ob_effect ctx cells ends room limit)`;;

let HT_OB_COMMIT = prove
 (ht_ob_commit_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_OB_FACT_BYTES) THEN
  MP_TAC(INST [`pc+655`,`pc:num`] (SPEC_ALL HT_FACT_MACHINE)) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ob_layout]) THEN
    REPEAT(FIRST_X_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ALLPAIRS;ALL])) THEN
    ASM_REWRITE_TAC[ht_fact_layout;ALLPAIRS;ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]);;
