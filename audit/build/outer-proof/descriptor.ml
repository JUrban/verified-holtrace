(* The descriptor loop records each field as an exact input slice. *)
needs "../outer-proof/drows.ml";;

let ht_descriptor_mc = define_assert_from_elf "ht_descriptor_mc" "../descriptor.o"
 ([0x48;0x85;0xf6;0x74;0x45;0x48;0x0f;0xb6;0x07;0x48;0x83;0xf8;
   0x5d;0x75;0x3b;0x48;0xff;0xc7;0x48;0xff;0xce;0x45;0x31;0xc0;
   0x48;0x85;0xc9;0x74;0x2d;0x49;0x89;0xf9;0xe8;0x28;0x00;0x00;
   0x00;0x48;0x85;0xc0;0x74;0x20;0x4c;0x89;0x0a;0x48;0x89;0x42;
   0x08;0x48;0x83;0xc2;0x10;0x48;0xff;0xc9;0x49;0xff;0xc0;0x48;
   0x85;0xf6;0x75;0xd8;0x49;0x83;0xf8;0x03;0x72;0x04;0x4c;0x89;
   0xc0;0xc3;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_dfield_mc))));;

let HT_DESCRIPTOR_EXEC = X86_MK_EXEC_RULE ht_descriptor_mc;;
let HT_DS_FIELD_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_descriptor_mc ht_dfield_mc 77;;

let ht_ds_input = new_definition
 `ht_ds_input pc stack ra a xs buf k m s <=>
    bytes_loaded s (word pc) ht_descriptor_mc /\ read RIP s = word(pc+24) /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RDI s = a /\ read RSI s = word(LENGTH xs) /\ read RDX s = buf /\
    read RCX s = word k /\ read R8 s = word m /\ ht_input s a xs`;;

let ht_ds_site = new_definition
 `ht_ds_site pc stack a xs buf k <=>
    LENGTH (xs:byte list) < 2 EXP 64 /\ k <= 2 EXP 60 /\
    ALL (nonoverlapping (word_sub stack (word 8):int64,8))
      [(word pc:int64,108);(a,LENGTH xs)] /\
    ALL (nonoverlapping (buf:int64,16*k))
      [(word pc,108);(word_sub stack (word 8),16);(a,LENGTH xs)]`;;

let ht_ds_writes = new_definition
 `ht_ds_writes stack buf k = [(word_sub stack (word 8):int64,8);(buf:int64,16*k)]`;;

let ht_ds_frame = new_definition
 `ht_ds_frame stack buf k s t <=>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    ht_protected (ht_ds_writes stack buf k) s t`;;

let ht_ds_start = new_definition
 `ht_ds_start = MAYCHANGE [RIP;RSP;RDI;RSI;RAX;R8] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_ds_push = new_definition
 `ht_ds_push stack =
    MAYCHANGE [RIP;RSP;R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let ht_ds_put = new_definition
 `ht_ds_put buf =
    MAYCHANGE [RIP;RSP;RDX;RCX;R8;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 buf;memory :> bytes64 (word_add buf (word 8))]`;;

let ht_ds_frame_tac defs =
  REWRITE_TAC (defs @ [ht_ds_frame;ht_ds_writes]) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC);;

let HT_DS_START_FRAME = prove
 (`!stack buf k s t. ht_ds_start s t ==> ht_ds_frame stack buf k s t`,
  ht_ds_frame_tac [ht_ds_start]);;

let HT_DS_PUSH_FRAME = prove
 (`!stack buf k s t. ht_ds_push stack s t ==> ht_ds_frame stack buf k s t`,
  ht_ds_frame_tac [ht_ds_push]);;

let HT_DS_PUT_FRAME = prove
 (`!stack buf k s t. ht_ds_put buf s t ==> ht_ds_frame stack buf (SUC k) s t`,
  ht_ds_frame_tac [ht_ds_put]);;

let HT_DS_START = prove
 (`!pc stack ra a xs buf k. LENGTH xs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_descriptor_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = a /\ read RSI s = word(LENGTH xs) /\ read RDX s = buf /\
          read RCX s = word k /\ ht_input s a xs)
     (\s. ht_tyr_bad stack ra s \/
          ?zs. xs = CONS (word 93:byte) zs /\
               ht_ds_input pc stack ra (word_add a (word 1)) zs buf k 0 s)
     ht_ds_start`,
  REWRITE_TAC[ht_ds_start;ht_tyr_bad;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `xs:byte list` list_CASES) THEN
  REWRITE_TAC[LENGTH;NOT_CONS_NIL;HT_INPUT_CONS] THEN REWRITE_TAC[ht_input] THEN DISCH_TAC THENL
   [X86_SIM_TAC HT_DESCRIPTOR_EXEC [1;2;3;4];ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word(SUC(LENGTH(t:byte list))):int64) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_DESCRIPTOR_EXEC (1--4) THEN
  ASM_CASES_TAC `h:byte = word 93` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[HT_DF_IS_END;th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_DESCRIPTOR_EXEC [5;6;7] THENL
   [X86_STEPS_TAC HT_DESCRIPTOR_EXEC [8] THEN ENSURES_FINAL_STATE_TAC THEN DISJ2_TAC THEN
    EXISTS_TAC `t:byte list` THEN ASM_REWRITE_TAC[ht_ds_input;ht_input;ADD1;WORD_ADD] THEN CONV_TAC WORD_RULE;
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let HT_DS_FULL = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_descriptor_mc /\ read RIP s = word(pc+24) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RCX s = word 0)
     (\s. ht_tyr_bad stack ra s)
     ht_ds_start`,
  REWRITE_TAC[ht_ds_start;ht_tyr_bad;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  X86_SIM_TAC HT_DESCRIPTOR_EXEC [1;2;3;4]);;

let HT_DS_FAIL = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_descriptor_mc /\ read RIP s = word(pc+37) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. ht_tyr_bad stack ra s)
     ht_ds_start`,
  REWRITE_TAC[ht_ds_start;ht_tyr_bad;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  X86_SIM_TAC HT_DESCRIPTOR_EXEC [1;2;3;4]);;

let ht_ds_shared = new_definition
 `ht_ds_shared pc stack ra a xs buf k m s <=>
    bytes_loaded s (word pc) ht_descriptor_mc /\ read (memory :> bytes64 stack) s = ra /\
    read R9 s = a /\ read RDX s = buf /\ read RCX s = word k /\ read R8 s = word m /\
    ht_input s a xs`;;

let HT_DS_PUSH = prove
 (`!pc stack ra a xs buf k m. ht_ds_site pc stack a xs buf (SUC k) ==>
    ensures x86
     (\s. ht_ds_input pc stack ra a xs buf (SUC k) m s)
     (\s. read RIP s = word(pc+77) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+37) /\
          read RDI s = a /\ read RSI s = word(LENGTH xs) /\
          ht_ds_shared pc stack ra a xs buf (SUC k) m s)
     (ht_ds_push stack)`,
  REWRITE_TAC[ht_ds_site;ht_ds_input;ht_ds_shared;ht_ds_push;SOME_FLAGS;ALL;ht_input] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(word(SUC k):int64) = 0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `SUC k < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC];ALL_TAC] THEN
  X86_SIM_TAC HT_DESCRIPTOR_EXEC (1--4) THEN CONV_TAC WORD_RULE);;

let HT_DS_ADVANCE = prove
 (`!pc stack a xs buf k bs zs.
    ht_ds_site pc stack a xs buf (SUC k) /\ xs = APPEND bs (CONS (word 93) zs)
    ==> ht_ds_site pc stack (word_add a (word(SUC(LENGTH bs)))) zs (word_add buf (word 16)) k /\
        LENGTH bs < 2 EXP 64 /\ LENGTH zs < 2 EXP 64 /\
        ALL (nonoverlapping (buf,16))
            (ht_ds_writes stack (word_add buf (word 16)) k)`,
  REWRITE_TAC[ht_ds_site;ht_ds_writes;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `(xs:byte list) = APPEND bs (CONS (word 93) zs)` SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_APPEND;LENGTH]) THEN
  SUBGOAL_THEN `16 + 16*k <= 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST [NONOVERLAPPING_TAC; ASM_ARITH_TAC]);;

let ht_ds_put_spec =
 `!pc stack ra a xs buf k m bs zs.
    ht_ds_site pc stack a xs buf (SUC k) /\ xs = APPEND bs (CONS (word 93) zs) /\
    ~(bs = []) /\ SUC m < 2 EXP 64 ==>
    ensures x86
     (\s. ht_ds_shared pc stack ra a xs buf (SUC k) m s /\
          read RIP s = word(pc+37) /\ read RSP s = stack /\ read RAX s = word(LENGTH bs) /\
          read RDI s = word_add a (word(SUC(LENGTH bs))) /\ read RSI s = word(LENGTH zs))
     (\s. read (memory :> bytes64 buf) s = a /\
          read (memory :> bytes64 (word_add buf (word 8))) s = word(LENGTH bs) /\
          ht_input s a xs /\
          (if zs = [] then
            read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
            read RAX s = (if 3 <= SUC m then word(SUC m) else word 0)
           else ht_ds_input pc stack ra (word_add a (word(SUC(LENGTH bs)))) zs
                    (word_add buf (word 16)) k (SUC m) s))
     (ht_ds_put buf)`;;

let HT_DS_PUT = prove
 (ht_ds_put_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`a:int64`;`xs:byte list`;`buf:int64`;`k:num`;
                `bs:byte list`;`zs:byte list`] HT_DS_ADVANCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o GEN_REWRITE_RULE I [ht_ds_site] o
    check (can (find_term (fun tm -> tm = `SUC k`)) o concl)) THEN
  SUBGOAL_THEN `~(val(word(LENGTH(bs:byte list)):int64) = 0) /\
                val(word(LENGTH(zs:byte list)):int64) = LENGTH zs /\
                val(word(SUC m):int64) = SUC m` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;LENGTH_EQ_NIL];ALL_TAC] THEN
  REWRITE_TAC[ht_ds_shared;ht_ds_put;SOME_FLAGS;ht_input] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_DESCRIPTOR_EXEC (1--8) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `val(word(LENGTH(zs:byte list)):int64) = LENGTH zs`;
      LENGTH_EQ_NIL]) THEN
  ASM_CASES_TAC `zs:byte list = []` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  X86_STEPS_TAC HT_DESCRIPTOR_EXEC [9] THENL
   [X86_STEPS_TAC HT_DESCRIPTOR_EXEC [10] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD;GSYM ADD1;ASSUME `val(word(SUC m):int64) = SUC m`]) THEN
    ASM_CASES_TAC `3 <= SUC m` THEN
    FIRST_X_ASSUM (fun h -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM NOT_LE;h]) THEN ASSUME_TAC h) THEN
    X86_STEPS_TAC HT_DESCRIPTOR_EXEC [11;12;13] THEN ENSURES_FINAL_STATE_TAC THEN
    UNDISCH_THEN `(xs:byte list) = APPEND bs [word 93]` SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[ADD1;WORD_ADD;LENGTH];ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN
  SUBGOAL_THEN `ht_input s9 (word_add a (word(SUC(LENGTH(bs:byte list))))) zs`
    (ASSUME_TAC o REWRITE_RULE[ht_input]) THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH (xs:byte list))) s9 = xs` THEN
    ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_APPEND;HT_INPUT_CONS;ADD1;WORD_ADD;WORD_ADD_ASSOC] THEN
    MESON_TAC[];ALL_TAC] THEN
  UNDISCH_THEN `(xs:byte list) = APPEND bs (CONS (word 93) zs)` SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[ht_ds_input;ht_input] THEN REWRITE_TAC[ADD1;WORD_ADD] THEN CONV_TAC WORD_RULE);;

let HT_DS_TRANS = prove
 (`!stack buf k s t u. ht_ds_frame stack buf k s t /\ ht_ds_frame stack buf k t u
     ==> ht_ds_frame stack buf k s u`,
  REWRITE_TAC[ht_ds_frame;ht_protected] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_DS_MORE = prove
 (`!stack buf k s t u. ht_ds_frame stack buf (SUC k) s t /\
    ht_ds_frame stack (word_add buf (word 16)) k t u
     ==> ht_ds_frame stack buf (SUC k) s u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_DS_TRANS THEN EXISTS_TAC `t:x86state` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [ht_ds_frame]) THEN
  REWRITE_TAC[ht_ds_frame;ht_protected;ht_ds_writes;ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

let HT_DS_ROW = prove
 (`!pc stack a xs buf k bs zs names s t.
    ht_ds_site pc stack a xs buf (SUC k) /\ xs = APPEND bs (CONS (word 93) zs) /\
    ALL (\c. ~(c = word 93)) bs /\ ~(bs = []) /\
    read (memory :> bytes64 buf) s = a /\
    read (memory :> bytes64 (word_add buf (word 8))) s = word(LENGTH bs) /\
    ht_input s a xs /\ ht_ds_frame stack (word_add buf (word 16)) k s t /\
    ht_ds_rows (word_add a (word(SUC(LENGTH bs)))) zs names (word_add buf (word 16)) t
    ==> ht_ds_rows a xs (CONS (MAP ht_char (MAP val bs)) names) buf t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`a:int64`;`xs:byte list`;`buf:int64`;`k:num`;
                `bs:byte list`;`zs:byte list`] HT_DS_ADVANCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ds_frame]) THEN
  MP_TAC(SPECL [`ht_ds_writes stack (word_add buf (word 16)) k`;`s:x86state`;`t:x86state`;
                `buf:int64`;`16`] HT_PROTECTED_WORDS) THEN
  ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN (fun h -> MAP_EVERY (MP_TAC o C SPEC h) [`0`;`8`]) THEN
  REWRITE_TAC[WORD_ADD_0;ARITH] THEN REPEAT DISCH_TAC THEN REWRITE_TAC[ht_ds_rows] THEN
  MAP_EVERY EXISTS_TAC [`bs:byte list`;`zs:byte list`] THEN ASM_REWRITE_TAC[HT_SYMBOL_BYTES] THEN
  SUBGOAL_THEN `ht_input t a xs` MP_TAC THENL
   [MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`ht_ds_writes stack (word_add buf (word 16)) k`;`s:x86state`] THEN
    UNDISCH_THEN `(xs:byte list) = APPEND bs (CONS (word 93) zs)` (K ALL_TAC) THEN
    ASM_REWRITE_TAC[ht_ds_writes;ALL] THEN
    UNDISCH_TAC `ht_ds_site pc stack a xs buf (SUC k)` THEN REWRITE_TAC[ht_ds_site;ALL] THEN
    STRIP_TAC THEN CONJ_TAC THEN NONOVERLAPPING_TAC;
    ASM_REWRITE_TAC[HT_INPUT_APPEND] THEN MESON_TAC[]]);;

let ht_ds_take_spec =
 `!pc stack ra a xs buf k m. ht_ds_site pc stack a xs buf (SUC k) ==>
    ensures x86
     (ht_ds_input pc stack ra a xs buf (SUC k) m)
     (\s. ht_tyr_bad stack ra s \/
       ?bs zs. xs = APPEND bs (CONS (word 93) zs) /\ ALL (\c. ~(c = word 93)) bs /\ ~(bs = []) /\
        ht_ds_shared pc stack ra a xs buf (SUC k) m s /\
        read RIP s = word(pc+37) /\ read RSP s = stack /\ read RAX s = word(LENGTH bs) /\
        read RDI s = word_add a (word(SUC(LENGTH bs))) /\ read RSI s = word(LENGTH zs))
     (ht_ds_frame stack buf (SUC k))`;;

let HT_DS_TAKE = prove
 (ht_ds_take_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`a:int64`;`xs:byte list`;
                `buf:int64`;`k:num`;`m:num`] HT_DS_PUSH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ds_frame] o MATCH_MP
      (SPECL [`stack:int64`;`buf:int64`;`SUC k`] HT_DS_PUSH_FRAME))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ds_shared]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ds_site]) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_DS_FIELD_BYTES) THEN
  MP_TAC(SPECL [`xs:byte list`;`pc+77`;`a:int64`;`word_sub stack (word 8):int64`;
                `word(pc+37):int64`] HT_DFIELD_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (STRIP_ASSUME_TAC o REWRITE_RULE[ht_df_saved])) THEN
  SUBGOAL_THEN `ht_ds_frame stack buf (SUC k) s u /\ ht_ds_shared pc stack ra a xs buf (SUC k) m u`
    STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_ds_frame;ht_protected;ht_ds_shared;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE];
    ALL_TAC] THEN
  REWRITE_TAC[ht_df_out;WORD_RULE `word_add (word_sub x y) y = x`;ADD_CLAUSES] THEN
  ASM_CASES_TAC `read RAX u = word 0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ds_shared] o
      check (fun h -> rand(concl h) = `u:x86state`)) THEN
    HT_CHAIN_TAC (SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_DS_FAIL) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o MATCH_MP (SPECL [`stack:int64`;`buf:int64`;`SUC k`] HT_DS_START_FRAME))) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_DS_TRANS THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`bs:byte list`;`zs:byte list`] THEN
  UNDISCH_THEN `(xs:byte list) = APPEND bs (CONS (word 93) zs)` SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[LENGTH]);;

let ht_ds_done = new_definition
 `ht_ds_done stack ra a xs buf k m s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ ?names.
       3 <= m + LENGTH names /\ LENGTH names <= k /\
       read RAX s = word(m + LENGTH names) /\ ht_ds_rows a xs names buf s)`;;

let ht_ds_loop_spec =
 `!k pc stack ra a xs buf m.
    ht_ds_site pc stack a xs buf k /\ m+k < 2 EXP 64 ==>
    ensures x86 (ht_ds_input pc stack ra a xs buf k m)
      (ht_ds_done stack ra a xs buf k m) (ht_ds_frame stack buf k)`;;

let ht_ds_loop_exit =
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  ASM_REWRITE_TAC[ht_ds_done];;

let HT_DS_LOOP = prove
 (ht_ds_loop_spec,
  INDUCT_TAC THEN REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_DS_FULL) THENL
     [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ds_input]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tyr_bad])
      (ASSUME_TAC o MATCH_MP (SPECL [`stack:int64`;`buf:int64`;`0`] HT_DS_START_FRAME))) THEN
    ht_ds_loop_exit;ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`a:int64`;`xs:byte list`;`buf:int64`;
    `k:num`;`m:num`] HT_DS_TAKE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[ht_tyr_bad] THEN STRIP_TAC THENL [ht_ds_loop_exit;ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`a:int64`;`xs:byte list`;`buf:int64`;
    `k:num`;`m:num`;`bs:byte list`;`zs:byte list`] HT_DS_PUT) THEN
  FIRST_X_ASSUM (fun h -> if lhs(concl h) = `xs:byte list` then LABEL_TAC "split" h else failwith "xs") THEN
  REMOVE_THEN "split" (fun h ->
   ANTS_TAC THENL [REWRITE_TAC[GSYM h] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
     DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ASSUME_TAC h]) THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (ASSUME_TAC o MATCH_MP (SPECL [`stack:int64`;`buf:int64`;`k:num`] HT_DS_PUT_FRAME))) THEN
  SUBGOAL_THEN `ht_ds_frame stack buf (SUC k) s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_DS_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THEN STRIP_TAC THENL
   [ht_ds_loop_exit THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN EXISTS_TAC `[MAP ht_char (MAP val (bs:byte list))]` THEN
    REWRITE_TAC[LENGTH;LE_SUC;LE_0;GSYM ADD1;ARITH_RULE `m + SUC 0 = SUC m`] THEN
    UNDISCH_THEN `(xs:byte list) = APPEND bs (CONS (word 93) zs)` (SUBST_ALL_TAC o REWRITE_RULE
       [ASSUME `zs:byte list = []`]) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[HT_INPUT_APPEND]) THEN
    REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[ht_ds_rows] THEN MAP_EVERY EXISTS_TAC [`bs:byte list`;`[]:byte list`] THEN
    ASM_REWRITE_TAC[HT_SYMBOL_BYTES];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`a:int64`;`xs:byte list`;`buf:int64`;`k:num`;
                `bs:byte list`;`zs:byte list`] HT_DS_ADVANCE) THEN
  UNDISCH_THEN `(xs:byte list) = APPEND bs (CONS (word 93) zs)` SUBST_ALL_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`pc:num`;`stack:int64`;`ra:int64`;
     `word_add a (word(SUC(LENGTH(bs:byte list)))):int64`;`zs:byte list`;
     `word_add buf (word 16):int64`;`SUC m`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_ds_frame stack buf (SUC k) s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_DS_MORE THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_ds_done] THEN STRIP_TAC THEN ht_ds_loop_exit THEN
  DISJ2_TAC THEN EXISTS_TAC `CONS (MAP ht_char (MAP val (bs:byte list))) names` THEN
  ASM_REWRITE_TAC[LENGTH;LE_SUC;ARITH_RULE `m + SUC n = SUC m + n`] THEN
  MATCH_MP_TAC HT_DS_ROW THEN MAP_EVERY EXISTS_TAC
    [`pc:num`;`stack:int64`;`k:num`;`zs:byte list`;`u:x86state`] THEN
  ASM_REWRITE_TAC[]);;

let HT_DS_FIRST = prove
 (`!pc stack a xs buf k zs. ht_ds_site pc stack a xs buf k /\ xs = CONS (word 93) zs
    ==> ht_ds_site pc stack (word_add a (word 1)) zs buf k`,
  REWRITE_TAC[ht_ds_site;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `(xs:byte list) = CONS (word 93) zs` SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST [NONOVERLAPPING_TAC; ASM_ARITH_TAC]);;

let ht_ds_result = new_definition
 `ht_ds_result stack ra a xs buf k s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ ?names zs.
       xs = CONS (word 93) zs /\ ht_descriptor (MAP val xs) = SOME names /\
       3 <= LENGTH names /\ LENGTH names <= k /\ read RAX s = word(LENGTH names) /\
       ht_ds_rows (word_add a (word 1)) zs names buf s)`;;

let ht_descriptor_spec =
 `!pc stack ra a xs buf k. ht_ds_site pc stack a xs buf k ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_descriptor_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = a /\ read RSI s = word(LENGTH xs) /\ read RDX s = buf /\
          read RCX s = word k /\ ht_input s a xs)
     (ht_ds_result stack ra a xs buf k)
     (ht_ds_frame stack buf k)`;;

let HT_DESCRIPTOR_MACHINE = prove
 (ht_descriptor_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ds_site]) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`a:int64`;`xs:byte list`;`buf:int64`;
    `k:num`] HT_DS_START) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (ASSUME_TAC o MATCH_MP (SPECL [`stack:int64`;`buf:int64`;`k:num`] HT_DS_START_FRAME))) THEN
  REWRITE_TAC[ht_tyr_bad] THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ds_result];ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`;`pc:num`;`stack:int64`;`ra:int64`;`word_add a (word 1):int64`;
    `zs:byte list`;`buf:int64`;`0`] HT_DS_LOOP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HT_DS_FIRST THEN EXISTS_TAC `xs:byte list` THEN ASM_MESON_TAC[];
      ASM_ARITH_TAC];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_ds_frame stack buf k s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_DS_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_ds_done;ADD_CLAUSES] THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ds_result] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`names:string list`;`zs:byte list`] THEN
  ASM_REWRITE_TAC[MAP;WORD_REDUCE_CONV `val(word 93:byte)`] THEN
  MATCH_MP_TAC HT_DS_DESCRIPTOR THEN
  MAP_EVERY EXISTS_TAC [`word_add a (word 1):int64`;`buf:int64`;`u:x86state`] THEN ASM_REWRITE_TAC[]);;
