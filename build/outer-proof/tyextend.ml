(* The extended b path calls the resolver and publishes only its result.
   A zero result can flow into the slot writer with an exhausted pool. *)
needs "../outer-proof/tycommit.ml";;

let ht_tyextend_mc = define_assert_from_elf "ht_tyextend_mc" "../tyextend.o"
 ([0xe8;0x22;0x00;0x00;0x00]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tycommit_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tyresolve_mc))));;

let HT_TYEXTEND_EXEC = X86_MK_EXEC_RULE ht_tyextend_mc;;
let HT_TEX_RESOLVE_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_tyextend_mc ht_tyresolve_mc 39;;
let HT_TEX_COMMIT_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_tyextend_mc ht_tycommit_mc 5;;

let ht_tex_entry = new_definition
 `ht_tex_entry a bs tbl ctx tb ws arr cap pc stack ra p ds i s <=>
    bytes_loaded s (word pc) ht_tyextend_mc /\ read RIP s = word pc /\
    read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_add ctx (word 456))) s = p /\
    read (memory :> bytes64 (word_add ctx (word 464))) s = word(LENGTH(ht_operators ds)) /\
    read (memory :> bytes64 (word_add ctx (word 472))) s = word i /\
    read RSP s = stack /\ read R12 s = arr /\ read R15 s = word cap /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RBX s = ctx /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
    read (memory :> bytes64 (word_add ctx (word 104))) s = word(LENGTH ws) /\
    read (memory :> bytes64 (word_add ctx (word 96))) s = tb /\
    ht_arena tb ws s /\ ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s`;;

let ht_tex_stack = new_definition
 `ht_tex_stack stack = word_sub stack (word 8):int64`;;

let ht_tex_clear = new_definition
 `ht_tex_clear a bs tbl ctx tb ws pc stack <=>
    ALL (nonoverlapping (ht_tex_stack stack,8))
      [(word pc:int64,1101);(stack,8);(a:int64,LENGTH(bs:byte list));(tbl,512);
       (ctx,480);(tb,8*LENGTH(ws:int64 list))]`;;

let ht_tex_push_spec =
 `!a bs tbl ctx tb ws arr cap pc stack ra p ds i.
    ht_tex_clear a bs tbl ctx tb ws pc stack ==>
    ensures x86
     (\s. ht_tex_entry a bs tbl ctx tb ws arr cap pc stack ra p ds i s)
     (\s. ht_tres_entry a bs tbl ctx tb ws arr cap (pc+39) (ht_tex_stack stack) s /\
          bytes_loaded s (word(pc+5)) ht_tycommit_mc /\
          read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 (ht_tex_stack stack)) s = word(pc+5) /\
          read (memory :> bytes64 (word_add ctx (word 456))) s = p /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = word(LENGTH(ht_operators ds)) /\
          read (memory :> bytes64 (word_add ctx (word 472))) s = word i)
     (ht_tres_call stack)`;;

let HT_TEX_PUSH = prove
 (ht_tex_push_spec,
  REWRITE_TAC[ht_tex_clear;ht_tex_stack;ht_tex_entry;ht_tres_entry;ht_tres_call;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_TYEXTEND_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TEX_RESOLVE_BYTES) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TEX_COMMIT_BYTES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let ht_tex_result = new_definition
 `ht_tex_result layout prior old us vs ds bs stack ra s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ ?ty.
       ht_full_type ds us (CONS 98 (MAP val (bs:byte list))) = SOME ty /\
       ht_known (ht_add_graph prior (val(read RAX s)) ty) old layout (CONS ty us) vs s)`;;

let ht_tex_return_spec =
 `!layout prior old us vs ds bs stack ra pc.
    ht_tc_site layout (pc+5) stack ==>
    ensures x86
     (\s. bytes_loaded s (word(pc+5)) ht_tycommit_mc /\
          ht_tres_result layout prior old us vs ds bs (ht_tex_stack stack) (word(pc+5)) s /\
          read RBX s = FST layout /\ read (memory :> bytes64 stack) s = ra)
     (ht_tex_result layout prior old us vs ds bs stack ra)
     (ht_tc_frame layout)`;;

let HT_TEX_RETURN = prove
 (ht_tex_return_spec,
  REWRITE_TAC[ensures;ht_tres_result;ht_tex_stack;WORD_RULE `word_add (word_sub x y) y = x`] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN
  ASM_CASES_TAC `read RAX s = word 0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [HT_CHAIN_TAC(SPECL [ht_chn_layout;`pc+5`;`stack:int64`;`ra:int64`] HT_TC_ZERO) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN REWRITE_TAC[ht_tyr_bad] THEN STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_tex_result];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ht_add_graph prior (val(read RAX s)) (ty:type)`;`old:num->term->bool`;
      ht_chn_layout;`us:type list`;`vs:term list`;`ty:type`;`read RAX s`;
      `pc+5`;`stack:int64`;`ra:int64`] HT_TYCOMMIT_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ht_add_graph];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_tex_result] THEN
  EXISTS_TAC `ty:type` THEN ASM_REWRITE_TAC[]);;

let ht_tex_inner = new_definition
 `ht_tex_inner layout stack arr cap =
    APPEND (ht_tres_writes (ht_tex_stack stack) arr cap)
           (ht_chn_writes layout (ht_tex_stack stack))`;;

let ht_tex_writes = new_definition
 `ht_tex_writes layout stack arr cap =
    CONS (ht_tex_stack stack,8)
      (APPEND (ht_tex_inner layout stack arr cap) (ht_tc_writes layout))`;;

let ht_tex_frame = new_definition
 `ht_tex_frame layout stack arr cap s t <=>
    read RBX t = read RBX s /\ read R12 t = read R12 s /\
    ht_protected (ht_tex_writes layout stack arr cap) s t`;;

let HT_TEX_FRAME = prove
 (`!layout stack arr cap s t u v.
    ht_tres_call stack s t /\ ht_tres_frame layout (ht_tex_stack stack) arr cap t u /\
    ht_tc_frame layout u v ==> ht_tex_frame layout stack arr cap s v`,
  REWRITE_TAC[ht_tres_frame;ht_tc_frame;ht_tex_frame;ht_tex_writes;ht_tex_inner] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tres_regs] o MATCH_MP HT_TRES_CALL) THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;ALL;ALL_APPEND;ht_tex_stack]) THEN
  REWRITE_TAC[ht_protected;ALL;ALL_APPEND;ht_tex_stack] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_TEX_RETURN_KEEP = prove
 (`!layout stack arr cap t u pc ra.
    ht_tres_frame layout (ht_tex_stack stack) arr cap t u /\
    ALLPAIRS nonoverlapping [(word(pc+5),34);(stack,8)] (ht_tex_inner layout stack arr cap) /\
    bytes_loaded t (word(pc+5)) ht_tycommit_mc /\
    read (memory :> bytes64 stack) t = ra ==>
    bytes_loaded u (word(pc+5)) ht_tycommit_mc /\
    read (memory :> bytes64 stack) u = ra`,
  REWRITE_TAC[ht_tres_frame;GSYM ht_tex_inner;ALLPAIRS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`ht_tex_inner layout stack arr cap`;`t:x86state`] THEN
    ASM_REWRITE_TAC[fst HT_TYCOMMIT_EXEC;ht_input;GSYM bytes_loaded];
    MP_TAC(SPECL [`ht_tex_inner layout stack arr cap`;`t:x86state`;`u:x86state`;`stack:int64`;`8`]
      HT_PROTECTED_WORDS) THEN
    ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
    ASM_REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES;LE_REFL]]);;

let ht_tex_site = new_definition
 `ht_tex_site layout a bs tbl ctx tb ws arr cap pc stack rs <=>
    ctx = FST layout /\ ht_tex_clear a bs tbl ctx tb ws pc stack /\
    ht_known_clear layout [(ht_tex_stack stack,8)] /\
    ALLPAIRS nonoverlapping rs [(ht_tex_stack stack,8)] /\
    ht_tres_room a bs tbl ctx tb ws arr cap (pc+39) (ht_tex_stack stack) /\
    ht_tres_site layout (pc+39) (ht_tex_stack stack) arr cap /\
    ALLPAIRS nonoverlapping (ht_tres_regions a bs ctx rs (pc+39) (ht_tex_stack stack))
                           (ht_tres_writes (ht_tex_stack stack) arr cap) /\
    ALLPAIRS nonoverlapping [(word(pc+5),34);(stack,8)] (ht_tex_inner layout stack arr cap) /\
    ht_tc_site layout (pc+5) stack`;;

let ht_tyextend_spec =
 `!a bs tbl ctx tb ws arr cap pc stack ra layout prior old us vs ds p rs i.
    ht_tex_site layout a bs tbl ctx tb ws arr cap pc stack rs /\
    ht_entries (ht_type_slot prior) us ws /\ prior i Ind /\
    ht_signature ds /\ LENGTH (ht_operators ds) < 2 EXP 64 ==>
    ensures x86
     (\s. ht_tex_entry a bs tbl ctx tb ws arr cap pc stack ra p ds i s /\
          ht_catalog rs prior p (ht_operators ds) s /\
          ht_known prior old layout us vs s)
     (ht_tex_result layout prior old us vs ds bs stack ra)
     (ht_tex_frame layout stack arr cap)`;;

let HT_TYEXTEND_MACHINE = prove
 (ht_tyextend_spec,
  REWRITE_TAC[ensures;ht_tex_site] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`;`bs:byte list`;`tbl:int64`;`ctx:int64`;`tb:int64`;`ws:int64 list`;
   `arr:int64`;`cap:num`;`pc:num`;`stack:int64`;`ra:int64`;`p:int64`;`ds:ht_entry list`;`i:num`]
   HT_TEX_PUSH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tres_regs;GSYM ht_tex_stack] o
               MATCH_MP HT_TRES_CALL) THEN
  MP_TAC(SPECL [`a:int64`;`bs:byte list`;`tbl:int64`;`ctx:int64`;`tb:int64`;`ws:int64 list`;
    `arr:int64`;`cap:num`;`pc+39`;`ht_tex_stack stack`;`word(pc+5):int64`;ht_chn_layout;
    `prior:num->type->bool`;`old:num->term->bool`;`us:type list`;`vs:term list`;
    `ds:ht_entry list`;`p:int64`;`rs:(int64#num)list`;`i:num`] HT_TYRESOLVE_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tres_entry]) THEN
    ASM_REWRITE_TAC[ht_tres_mem] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
       [`rs:(int64#num)list`;`[(ht_tex_stack stack,8)]`;`s:x86state`] THEN
      ASM_REWRITE_TAC[HT_CATALOG_FOOTPRINT];
      MATCH_MP_TAC HT_KNOWN_KEEP THEN MAP_EVERY EXISTS_TAC
       [`s:x86state`;`[(ht_tex_stack stack,8)]`] THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [ht_chn_layout;`stack:int64`;`arr:int64`;`cap:num`;`t:x86state`;`u:x86state`;
               `pc:num`;`ra:int64`] HT_TEX_RETURN_KEEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [ht_chn_layout;`prior:num->type->bool`;`old:num->term->bool`;
      `us:type list`;`vs:term list`;`ds:ht_entry list`;`bs:byte list`;`stack:int64`;`ra:int64`;
      `pc:num`] HT_TEX_RETURN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tres_frame]) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tres_entry]) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_tex_entry]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_TEX_FRAME THEN MAP_EVERY EXISTS_TAC [`t:x86state`;`u:x86state`] THEN
  ASM_REWRITE_TAC[]);;
