(* Resolve b payloads for all introduced operators and ind. This file
   follows the calls at offsets 5 and 36 and the fall-through at 75. *)
needs "../outer-proof/tyread.ml";;
needs "../outer-proof/op_footprint.ml";;

let ht_tyresolve_mc = define_assert_from_elf "ht_tyresolve_mc" "../tyresolve.o"
 ([0x49;0x8d;0x6c;0x24;0x10;0xe8;0x1d;0x01;0x00;0x00;0x48;0x85;
   0xc0;0x0f;0x84;0xd4;0x00;0x00;0x00;0x48;0x8b;0x93;0xc8;0x01;
   0x00;0x00;0x48;0x8b;0x8b;0xd0;0x01;0x00;0x00;0x4d;0x89;0xe8;
   0xe8;0xc1;0x00;0x00;0x00;0x48;0x85;0xc0;0x0f;0x84;0xb5;0x00;
   0x00;0x00;0x48;0x8b;0x93;0xd8;0x01;0x00;0x00;0x49;0x89;0x14;
   0x24;0x49;0x89;0x44;0x24;0x08;0x4c;0x89;0xe5;0x4d;0x8d;0x5d;
   0x02;0x31;0xc9]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tychain_mc)))
  @ [0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tylookup_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tyread_mc))));;

let HT_TYRESOLVE_EXEC = X86_MK_EXEC_RULE ht_tyresolve_mc;;
let HT_TRES_READ_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_tyresolve_mc ht_tyread_mc 295;;
let HT_TRES_LOOK_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_tyresolve_mc ht_tylookup_mc 234;;
let HT_TRES_BUILD_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_tyresolve_mc ht_tychain_mc 75;;

let ht_tres_call = new_definition
 `ht_tres_call stack =
    MAYCHANGE [RIP;RSP;RBP;RAX;RDX;RCX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let ht_tres_set = new_definition
 `ht_tres_set arr =
    MAYCHANGE [RIP;RSP;RBP;RAX;RDX;R11;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 arr;memory :> bytes64 (word_add arr (word 8))]`;;

let ht_tres_regs = new_definition
 `ht_tres_regs s t <=>
    read RBX t = read RBX s /\ read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R15 t = read R15 s /\ read RDI t = read RDI s /\ read RSI t = read RSI s`;;

let HT_TRES_CALL = prove
 (`!stack s t. ht_tres_call stack s t ==>
    ht_tres_regs s t /\ ht_protected [(word_sub stack (word 8),8)] s t`,
  REWRITE_TAC[ht_tres_call;ht_tres_regs] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_TRES_SET = prove
 (`!arr s t. ht_tres_set arr s t ==>
    ht_tres_regs s t /\ ht_protected [(arr,16)] s t`,
  REWRITE_TAC[ht_tres_set;ht_tres_regs] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_TRES_REJECT = prove
 (`!pc stack ra off. off = 10 \/ off = 41 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tyresolve_mc /\ read RIP s = word(pc+off) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. ht_tyr_bad stack ra s)
     (ht_tres_call stack)`,
  REWRITE_TAC[ht_tres_call;ht_tyr_bad;SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X86_SIM_TAC HT_TYRESOLVE_EXEC (1--4) THEN MONOTONE_MAYCHANGE_TAC);;

let HT_TRES_LOOK = prove
 (`!pc stack ctx a p count n.
    nonoverlapping (word pc,1062) (word_sub stack (word 8),8) /\ ~(a = word 0) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tyresolve_mc /\ read RIP s = word(pc+10) /\
          read RSP s = stack /\ read RAX s = a /\ read RBX s = ctx /\ read R13 s = n /\
          read (memory :> bytes64 (word_add ctx (word 456))) s = p /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = count)
     (\s. read RIP s = word(pc+234) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+41) /\
          read RDX s = p /\ read RCX s = count /\ read R8 s = n)
     (ht_tres_call stack)`,
  REWRITE_TAC[ht_tres_call;SOME_FLAGS;GSYM VAL_EQ_0] THEN REPEAT STRIP_TAC THEN
  X86_SIM_TAC HT_TYRESOLVE_EXEC (1--6));;

let HT_TRES_PREFIX = prove
 (`!pc stack ctx arr i j n.
    nonoverlapping (word pc,1062) (arr,16) /\ ~(j = word 0) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tyresolve_mc /\ read RIP s = word(pc+41) /\
          read RSP s = stack /\ read RAX s = j /\ read RBX s = ctx /\
          read R12 s = arr /\ read R13 s = word n /\
          read (memory :> bytes64 (word_add ctx (word 472))) s = i)
     (\s. read RIP s = word(pc+75) /\ read RSP s = stack /\
          read RBP s = arr /\ read RCX s = word 0 /\ read R11 s = word(SUC(SUC n)) /\
          read (memory :> bytes64 arr) s = i /\
          read (memory :> bytes64 (word_add arr (word 8))) s = j)
     (ht_tres_set arr)`,
  REWRITE_TAC[ht_tres_set;SOME_FLAGS;GSYM VAL_EQ_0;ADD1] THEN REPEAT STRIP_TAC THEN
  X86_SIM_TAC HT_TYRESOLVE_EXEC (1--8) THEN CONV_TAC WORD_RULE);;

let HT_TRES_PARAMS_SUFFIX = prove
 (`!n tys args params rest.
    ht_read_parameters tys n args = SOME(params,rest) ==> ?d. args = APPEND d rest`,
  INDUCT_TAC THEN REWRITE_TAC[ht_read_parameters;option_INJ;PAIR_EQ] THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `[]:num list` THEN ASM_REWRITE_TAC[APPEND];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `ht_read_index (LENGTH(tys:type list)) args` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `tail:num list` (fun th ->
      ASSUME_TAC (REWRITE_RULE[HT_READ_INDEX] th) THEN SUBST1_TAC th)))) THEN
  REWRITE_TAC[ht_bind;option_DISTINCT;FST;SND] THEN
  MP_TAC(ISPEC `ht_read_parameters tys n tail` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `xs:type list` (X_CHOOSE_THEN `zs:num list` (fun th ->
      ASSUME_TAC th THEN SUBST1_TAC th)))) THEN
  REWRITE_TAC[ht_bind;option_DISTINCT;option_INJ;FST;SND;PAIR_EQ] THEN STRIP_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `a:num list` ASSUME_TAC o MATCH_MP HT_INDEX_TRAIL) THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`tys:type list`;`tail:num list`;`xs:type list`;`zs:num list`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `APPEND a (d:num list)` THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC]);;

let HT_TRES_SUFFIX = prove
 (`!bs n args tys params rest.
    ht_read_mag (MAP val (bs:byte list)) = SOME(n,args) /\
    ht_read_parameters tys n args = SOME(params,rest) ==>
    ?ds zs. bs = APPEND ds zs /\ rest = MAP val zs`,
  REWRITE_TAC[HT_READ_MAG] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:num list` ASSUME_TAC o MATCH_MP HT_MAG_TRAIL)
    (X_CHOOSE_THEN `b:num list` ASSUME_TAC o MATCH_MP HT_TRES_PARAMS_SUFFIX)) THEN
  MATCH_MP_TAC HT_MAP_TRAIL THEN EXISTS_TAC `APPEND a (b:num list)` THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC]);;

let ht_tres_writes = new_definition
 `ht_tres_writes stack arr cap =
    [(word_sub stack (word 40):int64,40);(arr:int64,8*(2+cap))]`;;

let ht_tres_run = new_definition
 `ht_tres_run stack arr cap s t <=>
    read RBX t = read RBX s /\ read R12 t = read R12 s /\
    ht_protected (ht_tres_writes stack arr cap) s t`;;

let HT_TRES_SKIP = prove
 (`!stack arr cap s t. ht_tres_call stack s t ==> ht_tres_run stack arr cap s t`,
  REWRITE_TAC[ht_tres_call;ht_tres_run;ht_tres_writes] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_TRES_WRITE = prove
 (`!stack arr cap s t. ht_tres_set arr s t ==> ht_tres_run stack arr cap s t`,
  REWRITE_TAC[ht_tres_set;ht_tres_run;ht_tres_writes] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_TRES_TRANS = prove
 (`!stack arr cap s t u. ht_tres_run stack arr cap s t /\ ht_tres_run stack arr cap t u
     ==> ht_tres_run stack arr cap s u`,
  REWRITE_TAC[ht_tres_run;ht_protected] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_TRES_READ_KEEP = prove
 (`!stack arr cap s t.
    ht_tyr_frame (word_sub stack (word 8)) (word_add arr (word 16)) cap s t
    ==> ht_tres_run stack arr cap s t`,
  REWRITE_TAC[ht_tres_run;ht_tyr_frame;ht_tyr_writes;ht_tres_writes;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_tres_mem = new_definition
 `ht_tres_mem a bs ctx p ds rs i prior pc stack ra s <=>
    bytes_loaded s (word pc) ht_tyresolve_mc /\
    read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_add ctx (word 456))) s = p /\
    read (memory :> bytes64 (word_add ctx (word 464))) s = word(LENGTH(ht_operators ds)) /\
    read (memory :> bytes64 (word_add ctx (word 472))) s = word i /\
    ht_input s a bs /\ ht_catalog rs prior p (ht_operators ds) s`;;

let ht_tres_regions = new_definition
 `ht_tres_regions a bs ctx rs pc stack =
   APPEND [(word pc:int64,1062);(stack:int64,8);(word_add ctx (word 456):int64,24);
           (a:int64,LENGTH(bs:byte list))] rs`;;

let HT_TRES_MEM_KEEP = prove
 (`!a bs ctx p ds rs i prior pc stack ra s t w.
    ht_tres_mem a bs ctx p ds rs i prior pc stack ra s /\
    ht_protected w s t /\ ALLPAIRS nonoverlapping (ht_tres_regions a bs ctx rs pc stack) w
    ==> ht_tres_mem a bs ctx p ds rs i prior pc stack ra t`,
  REWRITE_TAC[ht_tres_mem;ht_tres_regions;APPEND;ALLPAIRS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`w:(int64#num)list`;`s:x86state`;`t:x86state`;
     `word_add ctx (word 456):int64`;`24`] HT_PROTECTED_WORDS) THEN
  ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN (fun h ->
   MAP_EVERY (MP_TAC o C SPEC h) [`0`;`8`;`16`]) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`w:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[fst HT_TYRESOLVE_EXEC;ht_input;GSYM bytes_loaded];
    MP_TAC(SPECL [`w:(int64#num)list`;`s:x86state`;`t:x86state`;`stack:int64`;`8`]
      HT_PROTECTED_WORDS) THEN
    ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
    ASM_REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES;LE_REFL];
    MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [`w:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC [`rs:(int64#num)list`;`w:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_CATALOG_FOOTPRINT]]);;

let ht_tres_room = new_definition
 `ht_tres_room a bs tbl ctx tb ws arr cap pc stack <=>
    LENGTH (bs:byte list) < 2 EXP 64 - 1 /\ LENGTH (ws:int64 list) <= 2 EXP 61 /\
    2 + cap <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 40):int64,40))
      [(word pc:int64,1062);(a,LENGTH bs);(tbl,512);(ctx,152);(tb,8*LENGTH ws)] /\
    ALL (nonoverlapping (arr:int64,8*(2 + cap)))
      [(word pc,1062);(a,LENGTH bs);(tbl,512);(ctx,152);(tb,8*LENGTH ws);
       (word_sub stack (word 40),48)]`;;

let ht_tres_entry = new_definition
 `ht_tres_entry a bs tbl ctx tb ws arr cap pc stack s <=>
    bytes_loaded s (word pc) ht_tyresolve_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read R12 s = arr /\ read R15 s = word cap /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RBX s = ctx /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
    read (memory :> bytes64 (word_add ctx (word 104))) s = word(LENGTH ws) /\
    read (memory :> bytes64 (word_add ctx (word 96))) s = tb /\
    ht_arena tb ws s /\ ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s`;;

let HT_TRES_ROOM = prove
 (`!a bs tbl ctx tb ws arr cap pc stack.
    ht_tres_room a bs tbl ctx tb ws arr cap pc stack ==>
    ht_tyr_room a bs tbl ctx tb ws (word_add arr (word 16)) cap
                (pc+295) (word_sub stack (word 8)) /\
    nonoverlapping (word pc,1062) (word_sub stack (word 8),8) /\
    nonoverlapping (word pc,1062) (arr,16) /\
    LENGTH bs < 2 EXP 64 /\ 2 + cap <= 2 EXP 61 /\
    nonoverlapping (arr,8*(2 + cap)) (word_sub stack (word 8),8)`,
  REWRITE_TAC[ht_tres_room;ht_tyr_room;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;ASM_ARITH_TAC;NONOVERLAPPING_TAC]);;

let HT_TRES_START = prove
 (`!a bs tbl ctx tb ws arr cap pc stack.
    ht_tres_room a bs tbl ctx tb ws arr cap pc stack ==>
    ensures x86
      (\s. ht_tres_entry a bs tbl ctx tb ws arr cap pc stack s)
      (\s. ht_tyr_in a bs tbl ctx tb ws (word_add arr (word 16)) cap
                 (pc+295) (word_sub stack (word 8)) (word(pc+10)) s)
      (ht_tres_call stack)`,
  REWRITE_TAC[ht_tres_room;ht_tres_entry;ht_tyr_in;ht_tres_call;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TYRESOLVE_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TRES_READ_BYTES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let ht_tres_values = new_definition
 `ht_tres_values prior arr (xs:(num#type)list) s <=>
    read R13 s = word(LENGTH xs) /\ ALL (\p. prior (FST p) (SND p)) xs /\
    ht_arena (word_add arr (word 16)) (MAP (\p. word(FST p)) (REVERSE xs)) s`;;

let ht_tres_decoded = new_definition
 `ht_tres_decoded prior tys arr cap a bs s <=>
    read RAX s = word 0 \/
    ?xs args ds zs. bs = APPEND ds zs /\ LENGTH xs <= cap /\
      ht_read_mag (MAP val (bs:byte list)) = SOME(LENGTH xs,args) /\
      LENGTH xs <= LENGTH args /\
      ht_read_parameters tys (LENGTH xs) args = SOME(MAP SND xs,MAP val zs) /\
      ht_tres_values prior arr xs s /\ read RAX s = word 1 /\
      read RDI s = word_add a (word(LENGTH ds)) /\ read RSI s = word(LENGTH zs)`;;

let HT_TRES_DECODE = prove
 (`!stack pc prior tys arr cap a bs s.
    ht_tyr_result (word_sub stack (word 8)) (word(pc+10)) prior tys
                  (word_add arr (word 16)) cap a bs s ==>
    read RIP s = word(pc+10) /\ read RSP s = stack /\ ht_tres_decoded prior tys arr cap a bs s`,
  REWRITE_TAC[ht_tyr_result;ht_tp_ok;ht_tres_decoded;ht_tres_values;
              WORD_RULE `word_add (word_sub x y) y = x`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`bs:byte list`;`n:num`;`args:num list`;`tys:type list`;
                `MAP SND (xs:(num#type)list)`;`rest:num list`] HT_TRES_SUFFIX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:byte list` (X_CHOOSE_THEN `zs:byte list`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`xs:(num#type)list`;`args:num list`;`ds:byte list`;`zs:byte list`] THEN
  UNDISCH_THEN `(bs:byte list) = APPEND ds zs` (fun h ->
   ASM_REWRITE_TAC[LENGTH_MAP] THEN REWRITE_TAC[h;LENGTH_APPEND;WORD_ADD] THEN CONV_TAC WORD_RULE));;

let ht_tres_read_spec =
 `!a bs tbl ctx tb ws arr cap pc stack prior tys.
    ht_tres_room a bs tbl ctx tb ws arr cap pc stack /\
    ht_entries (ht_type_slot prior) tys ws ==>
    ensures x86
      (ht_tres_entry a bs tbl ctx tb ws arr cap pc stack)
      (\s. read RIP s = word(pc+10) /\ read RSP s = stack /\
           ht_tres_decoded prior tys arr cap a bs s)
      (ht_tres_run stack arr cap)`;;

let HT_TRES_READ = prove
 (ht_tres_read_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TRES_ROOM) THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM (HT_CHAIN_TAC o MATCH_MP HT_TRES_START) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o MATCH_MP (SPECL [`stack:int64`;`arr:int64`;`cap:num`] HT_TRES_SKIP))) THEN
  MP_TAC(SPECL [`a:int64`;`bs:byte list`;`tbl:int64`;`ctx:int64`;`tb:int64`;`ws:int64 list`;
    `word_add arr (word 16):int64`;`cap:num`;`pc+295`;`word_sub stack (word 8):int64`;
    `word(pc+10):int64`;`prior:num->type->bool`;`tys:type list`] HT_TYREAD_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP HT_TRES_DECODE) (ASSUME_TAC o MATCH_MP HT_TRES_READ_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_TRES_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_TRES_MORE = prove
 (`!stack arr cap s t u. ht_tres_run stack arr cap s t /\ ht_tlu_base t u
     ==> ht_tres_run stack arr cap s u`,
  REWRITE_TAC[ht_tres_run;ht_tlu_base;ht_protected;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_TRES_VALUES_KEEP = prove
 (`!prior arr xs s t stack cap.
    ht_tres_values prior arr xs s /\ LENGTH xs <= cap /\
    nonoverlapping (arr,8*(2 + cap)) (word_sub stack (word 8),8) /\
    ht_tres_call stack s t ==> ht_tres_values prior arr xs t`,
  REWRITE_TAC[ht_tres_values] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tres_regs] o MATCH_MP HT_TRES_CALL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
   [`[(word_add arr (word 16):int64,8 * LENGTH(MAP (\p. word(FST p):int64)
     (REVERSE (xs:(num#type)list))))]`;`[(word_sub stack (word 8):int64,8)]`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_ARENA_FOOTPRINT;ALLPAIRS;ALL] THEN
  REWRITE_TAC[LENGTH_MAP;LENGTH_REVERSE] THEN NONOVERLAPPING_TAC);;

let HT_TRES_MORE_VALUES = prove
 (`!prior arr xs s t. ht_tres_values prior arr xs s /\ ht_tlu_base s t
    ==> ht_tres_values prior arr xs t`,
  REWRITE_TAC[ht_tres_values;ht_tlu_base;ht_arena;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let ht_tres_found = new_definition
 `ht_tres_found ds prior tys arr cap bs s <=>
    read RAX s = word 0 \/ ?xs k.
     LENGTH xs <= cap /\ ht_tres_values prior arr xs s /\
     prior (val(read RAX s)) (ht_stamp k) /\
     ht_full_type ds tys (CONS 98 (MAP val (bs:byte list))) = SOME(ht_tyapp k (MAP SND xs))`;;

let ht_tres_lookup_spec =
 `!a bs ctx p ds rs i prior pc stack ra arr cap tys.
    LENGTH (ht_operators ds) < 2 EXP 64 /\ ht_signature ds /\
    LENGTH bs < 2 EXP 64 /\ 2 + cap <= 2 EXP 61 /\
    nonoverlapping (word pc,1062) (word_sub stack (word 8),8) /\
    nonoverlapping (arr,8*(2 + cap)) (word_sub stack (word 8),8) /\
    ALLPAIRS nonoverlapping (ht_tres_regions a bs ctx rs pc stack) (ht_tres_writes stack arr cap) ==>
    ensures x86
     (\s. read RIP s = word(pc+10) /\ read RSP s = stack /\ read RBX s = ctx /\
          ~(read RAX s = word 0) /\ ht_tres_decoded prior tys arr cap a bs s /\
          ht_tres_mem a bs ctx p ds rs i prior pc stack ra s)
     (\s. read RIP s = word(pc+41) /\ read RSP s = stack /\
          ht_tres_found ds prior tys arr cap bs s)
     (ht_tres_run stack arr cap)`;;

let HT_TRES_LOOKUP = prove
 (ht_tres_lookup_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tres_mem]) THEN
  UNDISCH_TAC `ht_tres_decoded prior tys arr cap a bs s` THEN
  ASM_REWRITE_TAC[ht_tres_decoded] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tres_values]) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`read RAX s`;`p:int64`;
    `word(LENGTH(ht_operators ds)):int64`;`word(LENGTH(xs:(num#type)list)):int64`] HT_TRES_LOOK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP (SPECL [`stack:int64`;`arr:int64`;`cap:num`] HT_TRES_SKIP)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tres_regs] o MATCH_MP HT_TRES_CALL) THEN
  SUBGOAL_THEN `ht_tres_values prior arr xs t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_TRES_VALUES_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`stack:int64`;`cap:num`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_tres_mem a bs ctx p ds rs i prior pc stack ra t`
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tres_mem]) THENL
   [MATCH_MP_TAC HT_TRES_MEM_KEEP THEN MAP_EVERY EXISTS_TAC
     [`s:x86state`;`ht_tres_writes stack arr cap`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tres_run]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ht_operators ds`;`prior:num->type->bool`;`pc+234`;`p:int64`;
    `word_add a (word(LENGTH(ds':byte list))):int64`;`zs:byte list`;`LENGTH(xs:(num#type)list)`;
    `word_sub stack (word 8):int64`;`word(pc+41):int64`] HT_TYLOOKUP_LOOP) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `LENGTH(bs:byte list) < 2 EXP 64` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_CATALOG_STORE) THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TRES_LOOK_BYTES) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ht_input t a bs` THEN
    ASM_REWRITE_TAC[HT_INPUT_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
   [ALL_TAC;MATCH_MP_TAC HT_TRES_MORE THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]] THEN
  UNDISCH_THEN `(bs:byte list) = APPEND ds' zs` (K ALL_TAC) THEN
  ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y = x`;ht_tres_found] THEN
  ASM_CASES_TAC `read RAX u = word 0` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`ds:ht_entry list`;`tys:type list`;`MAP val (bs:byte list)`;
    `LENGTH(xs:(num#type)list)`;`args:num list`;`MAP SND (xs:(num#type)list)`;`zs:byte list`;
    `prior:num->type->bool`;`u:x86state`] HT_TLU_FULL_TYPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_MAP];STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`xs:(num#type)list`;`k:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_TRES_MORE_VALUES THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;

let HT_TRES_FILL = prove
 (`!prior arr xs i j k cap s t.
    ht_tres_values prior arr xs s /\ LENGTH xs <= cap /\ 2 + cap <= 2 EXP 61 /\
    prior i Ind /\ prior j (ht_stamp k) /\ ht_tres_set arr s t /\
    read (memory :> bytes64 arr) t = word i /\
    read (memory :> bytes64 (word_add arr (word 8))) t = word j
    ==> let rows = REVERSE (CONS (i,Ind) (CONS (j,ht_stamp k) xs)) in
        ALL (\p. prior (FST p) (SND p)) rows /\
        ht_arena arr (MAP (\p. word(FST p)) rows) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tres_values;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TRES_SET) THEN
  ASM_REWRITE_TAC[REVERSE;ALL_APPEND;ALL;HT_TP_ALL_REVERSE;MAP_APPEND;MAP;FST;SND;GSYM APPEND_ASSOC;APPEND] THEN
  MATCH_MP_TAC HT_ARENA_PREFIX THEN
  REWRITE_TAC[HT_ARENA_CONS;LENGTH;MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[GSYM ht_arena] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
     [`[(word_add arr (word 16):int64,8 * LENGTH(MAP (\p. word(FST p):int64)
       (REVERSE (xs:(num#type)list))))]`;`[(arr:int64,16)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_ARENA_FOOTPRINT;ALLPAIRS;ALL] THEN
    REWRITE_TAC[LENGTH_MAP;LENGTH_REVERSE] THEN
    SUBGOAL_THEN `8 * LENGTH(xs:(num#type)list) + 16 <= 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;NONOVERLAPPING_TAC];
    ASM_REWRITE_TAC[ht_arena;LENGTH;LT]]);;

let HT_TRES_ROOM_CHAIN = prove
 (`!layout stack arr cap n.
    ht_chn_room layout stack arr (2+cap) /\ n <= cap
    ==> ht_chn_room layout stack arr (SUC(SUC n))`,
  REWRITE_TAC[ht_chn_room] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`ht_chn_writes layout stack`;`arr:int64`;`8*(2 + cap)`;`0`;
                 `8*SUC(SUC n)`] HT_FRAME_SUBRANGE) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let ht_tres_frame = new_definition
 `ht_tres_frame layout stack arr cap s t <=>
    read RBX t = read RBX s /\ read R12 t = read R12 s /\
    ht_protected (APPEND (ht_tres_writes stack arr cap) (ht_chn_writes layout stack)) s t`;;

let HT_TRES_LAST = prove
 (`!layout stack arr cap s t u.
    ht_tres_run stack arr cap s t /\ ht_chn_frame layout stack t u
    ==> ht_tres_frame layout stack arr cap s u`,
  REWRITE_TAC[ht_tres_run;ht_chn_frame;ht_chn_regs;ht_tres_frame;ht_protected;ALL_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_TRES_FIRST = prove
 (`!layout stack arr cap s t u.
    ht_tres_run stack arr cap s t /\ ht_tres_frame layout stack arr cap t u
    ==> ht_tres_frame layout stack arr cap s u`,
  REWRITE_TAC[ht_tres_run;ht_tres_frame;ht_protected;ALL_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let ht_tres_site = new_definition
 `ht_tres_site layout pc stack arr cap <=>
    ht_chn_site layout (pc+75) stack /\ ht_chn_room layout stack arr (2+cap) /\
    ht_known_clear layout (ht_tres_writes stack arr cap)`;;

let ht_tres_result = new_definition
 `ht_tres_result layout prior old us vs ds bs stack ra s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ ?ty.
       ht_full_type ds us (CONS 98 (MAP val (bs:byte list))) = SOME ty /\
       ht_known (ht_add_graph prior (val(read RAX s)) ty) old layout us vs s)`;;

let ht_tres_finish_spec =
 `!layout prior old us vs ds bs i pc stack ra arr cap.
    ht_tres_site layout pc stack arr cap /\ prior i Ind /\
    2 + cap <= 2 EXP 61 /\ nonoverlapping (word pc,1062) (arr,16) /\
    nonoverlapping (stack,8) (arr,16) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tyresolve_mc /\ read RIP s = word(pc+41) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = FST layout /\ read R12 s = arr /\
          read (memory :> bytes64 (word_add (FST layout) (word 472))) s = word i /\
          ~(read RAX s = word 0) /\ ht_tres_found ds prior us arr cap bs s /\
          ht_known prior old layout us vs s)
     (ht_tres_result layout prior old us vs ds bs stack ra)
     (ht_tres_frame layout stack arr cap)`;;

let HT_TRES_FINISH = prove
 (ht_tres_finish_spec,
  REWRITE_TAC[ensures;ht_tres_site] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN UNDISCH_TAC `ht_tres_found ds prior us arr cap bs s` THEN
  ASM_REWRITE_TAC[ht_tres_found] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tres_values]) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;mk_icomb(`FST:A#B->A`,ht_chn_layout);
    `arr:int64`;`word i:int64`;`read RAX s`;`LENGTH(xs:(num#type)list)`] HT_TRES_PREFIX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tres_regs] o MATCH_MP HT_TRES_SET) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP (SPECL [`stack:int64`;`arr:int64`;`cap:num`] HT_TRES_WRITE)) THEN
  MP_TAC(SPECL [`xs:(num#type)list`;`k:num`;`i:num`;`val(read RAX s)`;`prior:num->type->bool`;
      `old:num->term->bool`;ht_chn_layout;`us:type list`;`vs:term list`;
      `pc+75`;`stack:int64`;`arr:int64`;`ra:int64`] HT_TYAPP_MACHINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TRES_ROOM_CHAIN THEN EXISTS_TAC `cap:num` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [MP_TAC(SPECL [`prior:num->type->bool`;`arr:int64`;`xs:(num#type)list`;`i:num`;
      `val(read RAX s)`;`k:num`;`cap:num`;`s:x86state`;`t:x86state`] HT_TRES_FILL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[WORD_VAL];REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC] THEN
    SUBGOAL_THEN `bytes_loaded t (word pc) ht_tyresolve_mc`
     (ASSUME_TAC o MATCH_MP HT_TRES_BUILD_BYTES) THENL
     [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
      MAP_EVERY EXISTS_TAC [`[(arr:int64,16)]`;`s:x86state`] THEN
      ASM_REWRITE_TAC[ALL;fst HT_TYRESOLVE_EXEC;ht_input;GSYM bytes_loaded];ALL_TAC] THEN
    MP_TAC(SPECL [`[(arr:int64,16)]`;`s:x86state`;`t:x86state`;`stack:int64`;`8`]
      HT_PROTECTED_WORDS) THEN
    ASM_REWRITE_TAC[ht_same_words;ALL] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
    ASM_REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES;LE_REFL] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[ht_chn_input;LENGTH_REVERSE;LENGTH] THEN
    MATCH_MP_TAC HT_KNOWN_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`ht_tres_writes stack arr cap`] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tres_run]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[ht_chn_answer] THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[ht_tres_result];
    MATCH_MP_TAC HT_TRES_LAST THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ht_tres_result] THEN DISJ2_TAC THEN
    EXISTS_TAC `ht_tyapp k (MAP SND (xs:(num#type)list))` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_TRES_LAST THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;

let ht_tres_live = new_definition
 `ht_tres_live layout prior old us vs ds a bs ctx p rs i pc stack ra arr s <=>
    read RBX s = ctx /\ read R12 s = arr /\
    ht_tres_mem a bs ctx p ds rs i prior pc stack ra s /\
    ht_known prior old layout us vs s`;;

let HT_TRES_LIVE = prove
 (`!layout prior old us vs ds a bs ctx p rs i pc stack ra arr cap s t.
    ht_tres_live layout prior old us vs ds a bs ctx p rs i pc stack ra arr s /\
    ht_tres_site layout pc stack arr cap /\
    ALLPAIRS nonoverlapping (ht_tres_regions a bs ctx rs pc stack) (ht_tres_writes stack arr cap) /\
    ht_tres_run stack arr cap s t
    ==> ht_tres_live layout prior old us vs ds a bs ctx p rs i pc stack ra arr t`,
  REWRITE_TAC[ht_tres_live;ht_tres_site;ht_tres_run] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_TRES_MEM_KEEP;MATCH_MP_TAC HT_KNOWN_KEEP] THEN
  MAP_EVERY EXISTS_TAC [`s:x86state`;`ht_tres_writes stack arr cap`] THEN ASM_REWRITE_TAC[]);;

let HT_TRES_FAIL = prove
 (`!layout prior old us vs ds bs pc stack ra arr cap off. off = 10 \/ off = 41 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tyresolve_mc /\ read RIP s = word(pc+off) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (ht_tres_result layout prior old us vs ds bs stack ra)
     (ht_tres_frame layout stack arr cap)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`off:num`] HT_TRES_REJECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tyr_bad])
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tres_run] o
      MATCH_MP (SPECL [`stack:int64`;`arr:int64`;`cap:num`] HT_TRES_SKIP))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_tres_result;ht_tres_frame] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected]) THEN
  REWRITE_TAC[ht_protected;ALL_APPEND] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let ht_tyresolve_spec =
 `!a bs tbl ctx tb ws arr cap pc stack ra layout prior old us vs ds p rs i.
    ctx = FST layout /\ ht_tres_room a bs tbl ctx tb ws arr cap pc stack /\
    ht_tres_site layout pc stack arr cap /\
    ALLPAIRS nonoverlapping (ht_tres_regions a bs ctx rs pc stack) (ht_tres_writes stack arr cap) /\
    ht_entries (ht_type_slot prior) us ws /\ prior i Ind /\
    ht_signature ds /\ LENGTH (ht_operators ds) < 2 EXP 64 ==>
    ensures x86
     (\s. ht_tres_entry a bs tbl ctx tb ws arr cap pc stack s /\
          ht_tres_mem a bs ctx p ds rs i prior pc stack ra s /\
          ht_known prior old layout us vs s)
     (ht_tres_result layout prior old us vs ds bs stack ra)
     (ht_tres_frame layout stack arr cap)`;;

let ht_tres_live_tac pre post =
  let live = SPECL [ht_chn_layout;`prior:num->type->bool`;`old:num->term->bool`;
      `us:type list`;`vs:term list`;`ds:ht_entry list`;`a:int64`;`bs:byte list`;`ctx:int64`;
      `p:int64`;`rs:(int64#num)list`;`i:num`;`pc:num`;`stack:int64`;`ra:int64`;`arr:int64`;
      `cap:num`;pre;post] HT_TRES_LIVE in
  MP_TAC live THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN(fun h -> ASSUME_TAC h THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[ht_tres_live] h) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[ht_tres_live;ht_tres_mem] h))];;

let ht_tres_close_tac pre =
  X_GEN_TAC `z:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_TRES_FIRST THEN EXISTS_TAC pre THEN ASM_REWRITE_TAC[];;

let ht_tres_fail_tac pre off =
  MP_TAC(SPECL [ht_chn_layout;`prior:num->type->bool`;`old:num->term->bool`;
    `us:type list`;`vs:term list`;`ds:ht_entry list`;`bs:byte list`;`pc:num`;`stack:int64`;
    `ra:int64`;`arr:int64`;`cap:num`;off] HT_TRES_FAIL) THEN
  ANTS_TAC THENL [REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ht_tres_close_tac pre];;

let HT_TYRESOLVE_MACHINE = prove
 (ht_tyresolve_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TRES_ROOM) THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_tres_live layout prior old us vs ds a bs ctx p rs i pc stack ra arr s` ASSUME_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tres_entry]) THEN
    ASM_REWRITE_TAC[ht_tres_live];ALL_TAC] THEN
  MP_TAC(SPECL [`a:int64`;`bs:byte list`;`tbl:int64`;`ctx:int64`;`tb:int64`;`ws:int64 list`;
    `arr:int64`;`cap:num`;`pc:num`;`stack:int64`;`prior:num->type->bool`;`us:type list`] HT_TRES_READ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ht_tres_live_tac `s:x86state` `t:x86state` THEN
  ASM_CASES_TAC `read RAX t = word 0` THENL [ht_tres_fail_tac `t:x86state` `10`;ALL_TAC] THEN
  MP_TAC(SPECL [`a:int64`;`bs:byte list`;`ctx:int64`;`p:int64`;`ds:ht_entry list`;`rs:(int64#num)list`;
    `i:num`;`prior:num->type->bool`;`pc:num`;`stack:int64`;`ra:int64`;`arr:int64`;
    `cap:num`;`us:type list`] HT_TRES_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_tres_run stack arr cap s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_TRES_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_tres_live_tac `s:x86state` `u:x86state` THEN
  ASM_CASES_TAC `read RAX u = word 0` THENL [ht_tres_fail_tac `u:x86state` `41`;ALL_TAC] THEN
  MP_TAC(SPECL [ht_chn_layout;`prior:num->type->bool`;`old:num->term->bool`;
    `us:type list`;`vs:term list`;`ds:ht_entry list`;`bs:byte list`;`i:num`;`pc:num`;
    `stack:int64`;`ra:int64`;`arr:int64`;`cap:num`] HT_TRES_FINISH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o
      REWRITE_RULE[ALL] o GEN_REWRITE_RULE I [ht_tres_room]) THEN NONOVERLAPPING_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL
   [UNDISCH_THEN (mk_eq(`ctx:int64`,mk_icomb(`FST:A#B->A`,ht_chn_layout)))
      (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ht_tres_close_tac `u:x86state`]);;
