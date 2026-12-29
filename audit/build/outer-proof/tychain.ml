(* Iterate the hidden-node operation over type IDs. The last operand
   comes first in ht_arena, so each iteration wraps the current tail. *)
needs "../outer-proof/tybuild.ml";;
needs "../outer-proof/projection_queue.ml";;
needs "../outer-proof/live_regions.ml";;
needs "../../proof/type_stamp.ml";;

let ht_tychain_mc = define_assert_from_elf "ht_tychain_mc" "../tychain.o"
 ([0xe8;0x29;0x00;0x00;0x00;0x48;0x85;0xc0;0x74;0x23;0x4d;0x85;
   0xdb;0x74;0x1e;0x49;0xff;0xcb;0x4a;0x8b;0x4c;0xdd;0x00;0x48;
   0xc1;0xe1;0x1f;0x48;0x01;0xc1;0x48;0xb8;0x00;0x00;0x00;0x00;
   0x00;0x00;0x00;0x80;0x48;0x01;0xc1;0xeb;0xd3;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tybuild_mc))));;

let HT_TYCHAIN_EXEC = X86_MK_EXEC_RULE ht_tychain_mc;;
let HT_TYCHAIN_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_tychain_mc ht_tybuild_mc 46;;

let ht_chn_push = new_definition
 `ht_chn_push stack =
    MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8))]`;;

let ht_chn_regs = new_definition
 `ht_chn_regs s t <=>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s`;;

let HT_CHN_PUSH_FRAME = prove
 (`!stack s t. ht_chn_push stack s t ==>
    ht_chn_regs s t /\ read R11 t = read R11 s /\ read RCX t = read RCX s /\
    ht_protected [(word_sub stack (word 8),8)] s t`,
  REWRITE_TAC[ht_chn_push;ht_chn_regs] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_CHN_PUSH = prove
 (`!pc stack. nonoverlapping (word pc,156) (word_sub stack (word 8),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tychain_mc /\ read RIP s = word pc /\ read RSP s = stack)
     (\s. bytes_loaded s (word pc) ht_tychain_mc /\
          read RIP s = word(pc+46) /\ read RSP s = word_sub stack (word 8) /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+5))
     (ht_chn_push stack)`,
  REWRITE_TAC[ht_chn_push] THEN REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TYCHAIN_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_chn_pop = new_definition
 `ht_chn_pop = MAYCHANGE [RIP;RSP;RAX;R11;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_CHN_POP_FRAME = prove
 (`!s t. ht_chn_pop s t ==> ht_chn_regs s t /\ read memory t = read memory s`,
  REWRITE_TAC[ht_chn_pop;ht_chn_regs] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN HT_READ_FRAME_TAC);;

let ht_chn_exit = new_definition
 `ht_chn_exit stack ra (a:int64) s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = a`;;

let HT_CHN_EXIT = prove
 (`!pc stack ra a n. a = word 0 \/ n = 0 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tychain_mc /\ read RIP s = word(pc+5) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RAX s = a /\ read R11 s = word n)
     (\s. ht_chn_exit stack ra a s)
     ht_chn_pop`,
  REWRITE_TAC[ht_chn_pop;ht_chn_exit;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `a:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [X86_SIM_TAC HT_TYCHAIN_EXEC (1--3);DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[GSYM VAL_EQ_0]) THEN
    X86_SIM_TAC HT_TYCHAIN_EXEC (1--5)]);;

let HT_CHN_NEXT = prove
 (`!pc stack arr n i a. ~(a:int64 = word 0) /\ SUC n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tychain_mc /\ read RIP s = word(pc+5) /\
          read RSP s = stack /\ read RAX s = a /\ read R11 s = word(SUC n) /\
          read RBP s = arr /\ read (memory :> bytes64 (word_add arr (word(8*n)))) s = word i)
     (\s. read RIP s = word pc /\ read RSP s = stack /\ read R11 s = word n /\
          read RCX s = ht_pack 2 i (val a))
     ht_chn_pop`,
  REWRITE_TAC[ht_chn_pop;SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(word(SUC n):int64 = word 0) /\ word_sub (word(SUC n):int64) (word 1) = word n`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0;VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;NOT_SUC] THEN REWRITE_TAC[ADD1] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  SUBGOAL_THEN `~(val (a:int64) = 0) /\ ~(val (word(SUC n):int64) = 0)`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0];ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TYCHAIN_EXEC (1--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_pack] THEN CONV_TAC WORD_RULE);;

let ht_chn_writes = new_definition
 `ht_chn_writes layout stack = CONS (word_sub stack (word 8),8)
                                   (ht_ty_writes layout (word_sub stack (word 8)))`;;

let ht_chn_frame = new_definition
 `ht_chn_frame layout stack s t <=>
    ht_chn_regs s t /\ ht_protected (ht_chn_writes layout stack) s t`;;

let ht_chn_site = new_definition
 `ht_chn_site layout pc stack <=>
    ht_ty_site layout (pc+46) 110 (word_sub stack (word 8)) /\
    nonoverlapping (word pc,156) (word_sub stack (word 8),8) /\
    ht_known_clear layout [(word_sub stack (word 8),8)] /\
    ALL (nonoverlapping (word pc,156)) (ht_chn_writes layout stack) /\
    ALL (nonoverlapping (stack,8)) (ht_chn_writes layout stack)`;;

let HT_CHN_LINK = prove
 (`!layout stack s t u.
    ht_chn_regs s t /\ ht_protected [(word_sub stack (word 8),8)] s t /\
    ht_ty_frame layout (word_sub stack (word 8)) t u ==>
    ht_chn_frame layout stack s u`,
  REWRITE_TAC[ht_chn_frame;ht_chn_regs;ht_chn_writes;ht_ty_frame;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

let HT_CHN_TAIL = prove
 (`!layout stack s t u.
    ht_chn_frame layout stack s t /\ ht_chn_regs t u /\ read memory u = read memory t ==>
    ht_chn_frame layout stack s u`,
  REWRITE_TAC[ht_chn_frame;ht_chn_regs;ht_protected;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_CHN_TRANS = prove
 (`!layout stack s t u.
    ht_chn_frame layout stack s t /\ ht_chn_frame layout stack t u ==>
    ht_chn_frame layout stack s u`,
  REWRITE_TAC[ht_chn_frame;ht_chn_regs;ht_protected] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

let HT_CHN_SAME = prove
 (`!prior old layout us vs s t. read memory t = read memory s /\ ht_known prior old layout us vs s ==>
    ht_known prior old layout us vs t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_KNOWN_KEEP THEN
  MAP_EVERY EXISTS_TAC [`s:x86state`;`[]:(int64#num)list`] THEN
  ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE] THEN
  SPEC_TAC (`layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num`,
            `layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_known_clear;GSYM ALLPAIRS_MEM;MEM]);;

let ht_chn_bind_spec =
 `!prior old layout us vs k ty pc stack n ra arr.
    ht_chn_site layout pc stack /\ ht_tykey (\i x. F) prior k ty
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_tychain_mc /\
           read RIP s = word pc /\ read RSP s = stack /\ read RBP s = arr /\
           read (memory :> bytes64 stack) s = ra /\ read R11 s = word n /\
           read RBX s = FST layout /\ read RCX s = k /\
           ht_known prior old layout us vs s)
      (\s. bytes_loaded s (word pc) ht_tychain_mc /\
           read RIP s = word(pc+5) /\ read RSP s = stack /\ read RBP s = arr /\
           read (memory :> bytes64 stack) s = ra /\ read R11 s = word n /\
           read RBX s = FST layout /\
           (read RAX s = word 0 \/
            ht_known (ht_add_graph prior (val(read RAX s)) ty) old layout us vs s))
      (ht_chn_frame layout stack)`;;

let HT_CHN_BIND = prove
 (ht_chn_bind_spec,
  REWRITE_TAC[ht_chn_site;ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`] HT_CHN_PUSH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP HT_CHN_PUSH_FRAME)) THEN
  MP_TAC (SPECL [`prior:num->type->bool`;`old:num->term->bool`;`layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num`;
    `us:type list`;`vs:term list`;`k:int64`;`ty:type`;`pc+46`;`word_sub stack (word 8):int64`;
    `word(pc+5):int64`] HT_TYBUILD_KNOWN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV(SPEC_ALL ht_chn_regs))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_TYCHAIN_BYTES THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HT_KNOWN_KEEP THEN MAP_EVERY EXISTS_TAC
       [`s:x86state`;`[(word_sub stack (word 8):int64,8)]`] THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_chn_frame layout stack s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_CHN_LINK THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV(SPEC_ALL ht_chn_frame))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV(SPEC_ALL ht_ty_frame))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV(SPEC_ALL ht_chn_regs))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub a (word 8)) (word 8):int64 = a`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC (BETA_RULE(ISPECL [`[(word pc:int64,LENGTH ht_tychain_mc)]`;
       `ht_chn_writes layout stack`;`\s. bytes_loaded s (word pc) ht_tychain_mc`;
       `s:x86state`;`u:x86state`] HT_FRAME)) THEN
    ASM_REWRITE_TAC[ALLPAIRS;HT_BYTES_FOOTPRINT;fst HT_TYCHAIN_EXEC];
    ASM_MESON_TAC[ht_chn_regs];
    MATCH_MP_TAC (BETA_RULE(ISPECL [`[(stack:int64,8)]`;
       `ht_chn_writes layout stack`;`\s. read (memory :> bytes64 stack) s = ra`;
       `s:x86state`;`u:x86state`] HT_FRAME)) THEN
    ASM_REWRITE_TAC[ALLPAIRS;HT_WORD_FOOTPRINT];
    ASM_MESON_TAC[ht_chn_regs]]);;

let HT_CHN_BOUND = prove
 (`!layout prior old us vs s i x.
    ht_space layout /\ ht_known prior old layout us vs s /\ prior i x
    ==> i < 2 EXP 31`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_space;ht_known;ht_types_store;ht_dictionary] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(types:num->type->bool) i x` ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (fun h -> MP_TAC (MATCH_MP HT_GRAPH_BOUND
    (CONJ h (ASSUME `(types:num->type->bool) i x`)))) THEN ASM_ARITH_TAC);;

let HT_CHN_DOMAIN = prove
 (`!layout prior old us vs s i x j y pc stack.
    ht_chn_site layout pc stack /\
    ht_known (ht_add_graph prior j y) old layout us vs s /\ prior i x ==>
    ht_tykey (\i x. F) (ht_add_graph prior j y) (ht_pack 2 i j) (Fun x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_tykey] THEN
  MAP_EVERY EXISTS_TAC [`2`;`i:num`;`j:num`] THEN
  ASM_REWRITE_TAC[ht_tyshape;ht_add_graph;ARITH_RULE `2 < 4`] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_chn_site;ht_ty_site] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_chn_site`)) THEN
  CONJ_TAC THEN MATCH_MP_TAC HT_CHN_BOUND THENL
   [MAP_EVERY EXISTS_TAC [`layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num`;
     `ht_add_graph prior j (y:type)`;`old:num->term->bool`;`us:type list`;`vs:term list`;`s:x86state`;`x:type`];
    MAP_EVERY EXISTS_TAC [`layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num`;
     `ht_add_graph prior j (y:type)`;`old:num->term->bool`;`us:type list`;`vs:term list`;`s:x86state`;`y:type`]] THEN
  ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[ht_add_graph]);;

let HT_CHN_FORGET = prove
 (`!prior i x j y old layout us vs s.
    ht_known (ht_add_graph (ht_add_graph prior i x) j y) old layout us vs s ==>
    ht_known (ht_add_graph prior j y) old layout us vs s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known;ht_add_graph] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let ht_chn_input = new_definition
 `ht_chn_input prior old layout us vs xs k pc stack arr ra s <=>
    bytes_loaded s (word pc) ht_tychain_mc /\
    read RIP s = word pc /\ read RSP s = stack /\ read RBP s = arr /\
    read (memory :> bytes64 stack) s = ra /\ read R11 s = word(LENGTH xs) /\
    read RBX s = FST layout /\ read RCX s = k /\
    ht_known prior old layout us vs s /\
    ALL (\p. prior (FST p) (SND p)) xs /\
    ht_arena arr (MAP (\p. word(FST p):int64) xs) s`;;

let ht_chn_room = new_definition
 `ht_chn_room layout stack arr n <=>
    n < 2 EXP 64 /\ ALL (nonoverlapping (arr,8*n)) (ht_chn_writes layout stack)`;;

let HT_CHN_LESS = prove
 (`!layout stack arr n. ht_chn_room layout stack arr (SUC n) ==>
    ht_chn_room layout stack arr n`,
  REWRITE_TAC[ht_chn_room] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`ht_chn_writes layout stack`;`arr:int64`;`8*SUC n`;`0`;`8*n`] HT_FRAME_SUBRANGE) THEN
  ASM_REWRITE_TAC[WORD_ADD_0;ARITH_RULE `0 + 8*n <= 8*SUC n`]);;

let HT_CHN_ARENA = prove
 (`!layout stack arr ws s t.
    ht_chn_room layout stack arr (LENGTH ws) /\ ht_chn_frame layout stack s t /\
    ht_arena arr ws s ==> ht_arena arr ws t`,
  REWRITE_TAC[ht_chn_room;ht_chn_frame] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
   [`[(arr:int64,8*LENGTH(ws:int64 list))]`;`ht_chn_writes layout stack`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_ARENA_FOOTPRINT;ALLPAIRS]);;

let HT_CHN_AFTER = prove
 (`!pc layout stack prior old us vs arr ra xs t u k a ty.
    ht_chn_site layout pc stack /\
    ht_known (ht_add_graph prior (val a) ty) old layout us vs t /\
    bytes_loaded t (word pc) ht_tychain_mc /\
    read RBP t = arr /\ read RBX t = FST layout /\
    read (memory :> bytes64 stack) t = ra /\
    ALL (\p. prior (FST p) (SND p)) xs /\
    ht_arena arr (MAP (\p. word(FST p):int64) xs) t /\
    read RIP u = word pc /\ read RSP u = stack /\ read R11 u = word(LENGTH xs) /\
    read RCX u = k /\ ht_chn_pop t u
    ==> ht_chn_input (ht_add_graph prior (val a) ty) old layout us vs xs k pc stack arr ra u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_chn_regs] o MATCH_MP HT_CHN_POP_FRAME) THEN
  ASM_REWRITE_TAC[ht_chn_input] THEN REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;bytelist;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[bytes_loaded;bytelist;READ_COMPONENT_COMPOSE];
    RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];
    MATCH_MP_TAC HT_CHN_SAME THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC (REWRITE_RULE[GSYM ALL_MEM]) THEN
    REWRITE_TAC[GSYM ALL_MEM;ht_add_graph] THEN ASM_SIMP_TAC[];
    RULE_ASSUM_TAC (REWRITE_RULE[ht_arena;READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[ht_arena;READ_COMPONENT_COMPOSE]]);;

let ht_chn_fold = new_recursive_definition list_RECURSION
 `(ht_chn_fold [] ty = ty) /\
  (ht_chn_fold (CONS (p:num#type) xs) ty = ht_chn_fold xs (Fun (SND p) ty))`;;

let ht_chn_answer = new_definition
 `ht_chn_answer layout prior old us vs ty stack ra s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ ht_known (ht_add_graph prior (val(read RAX s)) ty) old layout us vs s)`;;

let HT_CHN_DONE = prove
 (`!layout prior old us vs ty stack ra s t.
    (read RAX s = word 0 \/ ht_known (ht_add_graph prior (val(read RAX s)) ty) old layout us vs s) /\
    ht_chn_exit stack ra (read RAX s) t /\ ht_chn_pop s t ==>
    ht_chn_answer layout prior old us vs ty stack ra t`,
  REWRITE_TAC[ht_chn_exit;ht_chn_answer] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_CHN_POP_FRAME) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_CHN_SAME]);;

let HT_CHN_CONTINUE = prove
 (`!layout prior old us vs ty i x stack ra u.
    ht_chn_answer layout (ht_add_graph prior i x) old us vs ty stack ra u ==>
    ht_chn_answer layout prior old us vs ty stack ra u`,
  REWRITE_TAC[ht_chn_answer] THEN MESON_TAC[HT_CHN_FORGET]);;

let ht_chn_layout = mk_var("layout",type_of ht_layout_tm);;

let ht_chn_loop_spec =
 `!xs prior old layout us vs k ty pc stack arr ra.
    ht_chn_site layout pc stack /\ ht_chn_room layout stack arr (LENGTH xs) /\
    ht_tykey (\i x. F) prior k ty
    ==> ensures x86
      (ht_chn_input prior old layout us vs xs k pc stack arr ra)
      (ht_chn_answer layout prior old us vs (ht_chn_fold xs ty) stack ra)
      (ht_chn_frame layout stack)`;;

let ht_chn_enter_tac xs =
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_chn_input]) THEN
  MP_TAC (SPECL [`prior:num->type->bool`;`old:num->term->bool`;ht_chn_layout;
    `us:type list`;`vs:term list`;`k:int64`;`ty:type`;`pc:num`;`stack:int64`;
    mk_comb(`LENGTH:(num#type)list->num`,xs);`ra:int64`;`arr:int64`] HT_CHN_BIND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC);;

let ht_chn_end_tac xs =
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`ra:int64`;`read RAX t`;
     mk_comb(`LENGTH:(num#type)list->num`,xs)] HT_CHN_EXIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_CHN_POP_FRAME) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_chn_fold] THEN MATCH_MP_TAC HT_CHN_DONE THEN
    EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_CHN_TAIL THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]];;

let HT_CHN_LOOP = prove
 (ht_chn_loop_spec,
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [ht_chn_enter_tac `[]:(num#type)list` THEN ht_chn_end_tac `[]:(num#type)list`;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num#type`;`xs:(num#type)list`] THEN DISCH_THEN(LABEL_TAC "loop") THEN
  ht_chn_enter_tac `CONS (p:num#type) xs` THEN
  ASM_CASES_TAC `read RAX t = word 0` THENL
   [ht_chn_end_tac `CONS (p:num#type) xs`;ALL_TAC] THEN
  SUBGOAL_THEN `ht_known (ht_add_graph prior (val(read RAX t)) ty) old layout us vs t`
   ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_CHN_LESS o REWRITE_RULE[LENGTH]) THEN
  SUBGOAL_THEN `ht_arena arr (MAP (\p:num#type. word(FST p):int64) (CONS p xs)) t`
    MP_TAC THENL
   [MATCH_MP_TAC HT_CHN_ARENA THEN MAP_EVERY EXISTS_TAC [ht_chn_layout;`stack:int64`;`s:x86state`] THEN
    ASM_REWRITE_TAC[LENGTH_MAP];REWRITE_TAC[MAP;HT_ARENA_CONS;LENGTH_MAP] THEN STRIP_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ALL;LENGTH]) THEN
  REPEAT(FIRST_X_ASSUM (fun th -> if is_conj(concl th) then STRIP_ASSUME_TAC th else failwith "and")) THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`arr:int64`;`LENGTH(xs:(num#type)list)`;
     `FST(p:num#type)`;`read RAX t`] HT_CHN_NEXT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_chn_room];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_CHN_POP_FRAME) THEN
  REMOVE_THEN "loop" (MP_TAC o SPECL
   [`ht_add_graph prior (val(read RAX t)) (ty:type)`;`old:num->term->bool`;ht_chn_layout;
    `us:type list`;`vs:term list`;`ht_pack 2 (FST(p:num#type)) (val(read RAX t))`;
    `Fun (SND(p:num#type)) ty`;`pc:num`;`stack:int64`;`arr:int64`;`ra:int64`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_CHN_DOMAIN THEN
    MAP_EVERY EXISTS_TAC [ht_chn_layout;`old:num->term->bool`;`us:type list`;`vs:term list`;
      `t:x86state`;`pc:num`;`stack:int64`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [MATCH_MP_TAC HT_CHN_AFTER THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_chn_fold] THEN MATCH_MP_TAC HT_CHN_CONTINUE THEN
    MAP_EVERY EXISTS_TAC [`val(read RAX t)`;`ty:type`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_CHN_TRANS THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_CHN_TAIL THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]);;

let HT_CHN_APPEND = prove
 (`!xs ys ty. ht_chn_fold (APPEND xs ys) ty = ht_chn_fold ys (ht_chn_fold xs ty)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;ht_chn_fold]);;

let HT_CHN_REVERSE = prove
 (`!xs. ht_chn_fold (REVERSE xs) Bool = ht_tyargs (MAP SND xs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[REVERSE;MAP;HT_CHN_APPEND;ht_chn_fold;ht_tyargs]);;

let HT_CHN_BOOL = prove
 (`!prior. ht_tykey (\i x. F) prior (word 0) Bool`,
  GEN_TAC THEN REWRITE_TAC[ht_tykey] THEN MAP_EVERY EXISTS_TAC [`0`;`0`;`0`] THEN
  REWRITE_TAC[ht_tyshape;ht_pack] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_TYARGS_MACHINE = prove
 (`!xs prior old layout us vs pc stack arr ra.
    ht_chn_site layout pc stack /\ ht_chn_room layout stack arr (LENGTH xs)
    ==> ensures x86
      (ht_chn_input prior old layout us vs (REVERSE xs) (word 0) pc stack arr ra)
      (ht_chn_answer layout prior old us vs (ht_tyargs (MAP SND xs)) stack ra)
      (ht_chn_frame layout stack)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM HT_CHN_REVERSE] THEN
  MATCH_MP_TAC HT_CHN_LOOP THEN ASM_REWRITE_TAC[HT_CHN_BOOL;LENGTH_REVERSE]);;

let HT_TYAPP_MACHINE = prove
 (`!xs k i j prior old layout us vs pc stack arr ra.
    ht_chn_site layout pc stack /\ ht_chn_room layout stack arr (SUC(SUC(LENGTH xs)))
    ==> ensures x86
      (ht_chn_input prior old layout us vs
        (REVERSE (CONS (i,Ind) (CONS (j,ht_stamp k) xs))) (word 0) pc stack arr ra)
      (ht_chn_answer layout prior old us vs (ht_tyapp k (MAP SND xs)) stack ra)
      (ht_chn_frame layout stack)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPEC `CONS (i:num,Ind) (CONS (j:num,ht_stamp k) xs)` HT_TYARGS_MACHINE) THEN
  REWRITE_TAC[MAP;SND;ht_tyargs;LENGTH;ht_tyapp] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let HT_CHN_STAMP = prove
 (`!k i. ht_tyargs (MAP SND (REPLICATE k (i:num,Bool))) = ht_stamp k`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ht_tyargs;ht_stamp;REPLICATE;MAP;SND]);;

let HT_STAMP_MACHINE = prove
 (`!k i prior old layout us vs pc stack arr ra.
    ht_chn_site layout pc stack /\ ht_chn_room layout stack arr k
    ==> ensures x86
      (ht_chn_input prior old layout us vs
        (REVERSE (REPLICATE k (i,Bool))) (word 0) pc stack arr ra)
      (ht_chn_answer layout prior old us vs (ht_stamp k) stack ra)
      (ht_chn_frame layout stack)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPEC `REPLICATE k (i:num,Bool)` HT_TYARGS_MACHINE) THEN
  REWRITE_TAC[HT_CHN_STAMP;LENGTH_REPLICATE] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;
