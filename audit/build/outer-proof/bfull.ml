(* Dispatch primitive keys to direct interning. Pass everything else
   to the checked operator directory using the original payload. *)
needs "../outer-proof/bkey.ml";;

let ht_bfull_mc = define_assert_from_elf "ht_bfull_mc" "../bfull.o"
 ([0x48;0x89;0xfd;0x49;0x89;0xf6;0x48;0x8b;0x93;0x90;0x00;0x00;
   0x00;0x48;0x8b;0x4b;0x68;0x4c;0x8b;0x43;0x60;0xe8;0xd7;0x04;
   0x00;0x00;0x48;0x83;0xf8;0xff;0x74;0x10;0x48;0x83;0xf8;0x01;
   0x74;0x0a;0x48;0x89;0xc1;0xe8;0x55;0x04;0x00;0x00;0xeb;0x0b;
   0x48;0x89;0xef;0x4c;0x89;0xf6]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tyextend_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tybuild_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_tycon_mc))));;

let HT_BFULL_EXEC = X86_MK_EXEC_RULE ht_bfull_mc;;
let HT_BF_EXTEND_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_bfull_mc ht_tyextend_mc 54;;
let HT_BF_COMMIT_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_bfull_mc ht_tycommit_mc 59;;
let HT_BF_BUILD_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_bfull_mc ht_tybuild_mc 1155;;

let ht_bf_entry = new_definition
 `ht_bf_entry a bs tbl ctx tb ws arr cap pc stack ra p ds i s <=>
    bytes_loaded s (word pc) ht_bfull_mc /\ read RIP s = word pc /\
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

let ht_bf_area = new_definition
 `ht_bf_area stack = (word_sub stack (word 80):int64,80)`;;

let ht_bf_room = new_definition
 `ht_bf_room a bs tbl ctx tb ws pc stack <=>
    LENGTH (bs:byte list) < 2 EXP 64 - 1 /\ LENGTH (ws:int64 list) <= 2 EXP 61 /\
    ALL (nonoverlapping (ht_bf_area stack))
      [(word pc:int64,1843);(stack,8);(a:int64,LENGTH bs);(tbl,512);
       (ctx,480);(tb,8*LENGTH ws)]`;;

let ht_bf_changes = new_definition
 `ht_bf_changes stack =
    MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11;RBP;R14] ,,
    MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16));
               memory :> bytes64 (word_sub stack (word 24));
               memory :> bytes64 (word_sub stack (word 32));
               memory :> bytes64 (word_sub stack (word 40));
               memory :> bytes64 (word_sub stack (word 48));
               memory :> bytes64 (word_sub stack (word 56));
               memory :> bytes64 (word_sub stack (word 64));
               memory :> bytes64 (word_sub stack (word 72));
               memory :> bytes64 (word_sub stack (word 80))]`;;

let HT_BF_CHANGES = prove
 (`!stack s t. ht_bf_changes stack s t ==>
    read RBX t = read RBX s /\ read R12 t = read R12 s /\ ht_protected [ht_bf_area stack] s t`,
  REWRITE_TAC[ht_bf_changes;ht_bf_area] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let ht_bf_fast = new_definition
 `ht_bf_fast ctx k pc stack ra s <=>
    bytes_loaded s (word pc) ht_bfull_mc /\
    read RIP s = word(pc+1155) /\ read RSP s = word_sub stack (word 8) /\
    read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+46) /\
    read (memory :> bytes64 stack) s = ra /\
    read RBX s = ctx /\ read RCX s = k`;;

let ht_bf_head_spec =
 `!a bs tbl ctx tb ws arr cap pc stack ra p ds i.
    ht_bf_room a bs tbl ctx tb ws pc stack ==>
    ensures x86
     (\s. ht_bf_entry a bs tbl ctx tb ws arr cap pc stack ra p ds i s)
     (\s. ht_tex_entry a bs tbl ctx tb ws arr cap (pc+54) stack ra p ds i s \/
          ?k. ht_key_word(ht_tycon_key ws (MAP val bs)) = k /\ ht_bfast k /\
              ht_bf_fast ctx k pc stack ra s)
     (ht_bf_changes stack)`;;

let HT_BF_HEAD = prove
 (ht_bf_head_spec,
  REWRITE_TAC[ht_bf_room;ht_bf_area;ht_bf_entry;ht_bf_changes;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_BFULL_EXEC (1--6) THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_bfull_mc,HT_BFULL_EXEC,1265,ht_tycon_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] HT_TYCON_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`ws:int64 list`;`tb:int64`;`pc+1265`;
    `word_sub stack (word 8):int64`;`word(pc+26):int64`] 7 THEN
  HT_PAIR_STACK_TAC THEN
  ABBREV_TAC `k = ht_key_word(ht_tycon_key ws (MAP val (bs:byte list)))` THEN
  ASM_CASES_TAC `k:int64 = word 18446744073709551615` THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `k:int64 = word 18446744073709551615`]) THEN
    X86_STEPS_TAC HT_BFULL_EXEC (8--11) THEN ENSURES_FINAL_STATE_TAC THEN DISJ1_TAC THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BF_EXTEND_BYTES) THEN
    ASM_REWRITE_TAC[ht_tex_entry;ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena];ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word_sub k (word 18446744073709551615):int64) = 0)`
    (fun h -> X86_STEPS_TAC HT_BFULL_EXEC [8] THEN RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_EQ];ALL_TAC] THEN
  X86_STEPS_TAC HT_BFULL_EXEC [9;10] THEN
  ASM_CASES_TAC `k:int64 = word 1` THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `k:int64 = word 1`;WORD_SUB_REFL;VAL_WORD_0]) THEN
    X86_STEPS_TAC HT_BFULL_EXEC (11--13) THEN ENSURES_FINAL_STATE_TAC THEN DISJ1_TAC THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BF_EXTEND_BYTES) THEN
    ASM_REWRITE_TAC[ht_tex_entry;ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word_sub k (word 1):int64) = 0)`
     (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL [ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0;VAL_EQ];ALL_TAC] THEN
  X86_STEPS_TAC HT_BFULL_EXEC (11--13) THEN ENSURES_FINAL_STATE_TAC THEN
  DISJ2_TAC THEN EXISTS_TAC `k:int64` THEN ASM_REWRITE_TAC[ht_bf_fast;ht_bfast]);;

let ht_bf_transfer = new_definition
 `ht_bf_transfer s t <=>
    read RAX t = read RAX s /\ read RSP t = read RSP s /\
    read RBX t = read RBX s /\ read R12 t = read R12 s /\ read memory t = read memory s`;;

let HT_BF_JUMP = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_bfull_mc /\ read RIP s = word(pc+46))
     (\s. read RIP s = word(pc+59))
     ht_bf_transfer`,
  GEN_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC `MAYCHANGE [RIP] ,, MAYCHANGE [events]` THEN
  REWRITE_TAC[subsumed;ht_bf_transfer] THEN CONJ_TAC THENL
   [HT_READ_FRAME_TAC;X86_SIM_TAC HT_BFULL_EXEC [1]]);;

let ht_bf_quick = new_definition
 `ht_bf_quick layout stack s t <=>
    read RBX t = read RBX s /\ read R12 t = read R12 s /\
    ht_protected (APPEND (ht_ty_writes layout (word_sub stack (word 8))) (ht_tc_writes layout)) s t`;;

let HT_BF_QUICK = prove
 (`!layout stack s t u v.
    ht_ty_frame layout (word_sub stack (word 8)) s t /\
    ht_bf_transfer t u /\ ht_tc_frame layout u v
    ==> ht_bf_quick layout stack s v`,
  REWRITE_TAC[ht_ty_frame;ht_tc_frame;ht_bf_transfer;ht_bf_quick;ht_protected;ALL_APPEND;
              READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  TRANS_TAC EQ_TRANS `read (bytes(a,n)) (read memory t)` THEN
  CONJ_TAC THENL [ALL_TAC;ASM_SIMP_TAC[]] THEN
  UNDISCH_THEN `read memory u = read memory t` (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]);;

let ht_bf_direct_spec =
 `!layout prior old us vs ds bs ty k pc stack ra.
    ht_ty_site layout (pc+1155) 110 (word_sub stack (word 8)) /\
    ht_tc_site layout (pc+59) stack /\
    ALLPAIRS nonoverlapping [(word pc,1843);(stack,8)] (ht_ty_writes layout (word_sub stack (word 8))) /\
    ht_full_type ds us (CONS 98 (MAP val bs)) = SOME ty /\ ht_tykey (\i x. F) prior k ty
    ==> ensures x86
      (\s. ht_bf_fast (FST layout) k pc stack ra s /\ ht_known prior old layout us vs s)
      (ht_tex_result layout prior old us vs ds bs stack ra)
      (ht_bf_quick layout stack)`;;

let HT_BF_DIRECT = prove
 (ht_bf_direct_spec,
  REWRITE_TAC[ensures;ALLPAIRS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN REWRITE_TAC[ht_bf_fast] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BF_BUILD_BYTES) THEN
  MP_TAC(SPECL [`prior:num->type->bool`;`old:num->term->bool`;ht_chn_layout;`us:type list`;
   `vs:term list`;`k:int64`;`ty:type`;`pc+1155`;`word_sub stack (word 8):int64`;
   `word(pc+46):int64`] HT_TYBUILD_KNOWN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "status"))) ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ty_frame]) THEN
  SUBGOAL_THEN `bytes_loaded t (word pc) ht_bfull_mc` ASSUME_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [`ht_ty_writes layout (word_sub stack (word 8))`;`s:x86state`] THEN
    ASM_REWRITE_TAC[fst HT_BFULL_EXEC;ht_input;GSYM bytes_loaded];ALL_TAC] THEN
  MP_TAC(SPECL [`ht_ty_writes layout (word_sub stack (word 8))`;`s:x86state`;`t:x86state`;
                `stack:int64`;`8`] HT_PROTECTED_WORDS) THEN
  ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
  ASM_REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES;LE_REFL] THEN DISCH_TAC THEN
  HT_CHAIN_TAC (SPEC `pc:num` HT_BF_JUMP) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_bf_transfer]) THEN
  MP_TAC(SPECL [ht_chn_layout;`prior:num->type->bool`;`old:num->term->bool`;
      `us:type list`;`vs:term list`;`ds:ht_entry list`;`bs:byte list`;`stack:int64`;`ra:int64`;
      `pc+54`] HT_TEX_RETURN) THEN
  REWRITE_TAC[ARITH_RULE `(pc+54)+5 = pc+59`] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_BF_COMMIT_BYTES) THEN
    SUBGOAL_THEN `bytes_loaded u (word(pc+59)) ht_tycommit_mc /\
                  read (memory :> bytes64 stack) u = ra` STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
    ASM_REWRITE_TAC[ht_tres_result;ht_tex_stack] THEN
    REMOVE_THEN "status" (DISJ_CASES_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN EXISTS_TAC `ty:type` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_CHN_SAME THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BF_QUICK THEN MAP_EVERY EXISTS_TAC [`t:x86state`;`u:x86state`] THEN
  ASM_REWRITE_TAC[]);;

let ht_bf_writes = new_definition
 `ht_bf_writes layout stack arr cap =
    CONS (ht_bf_area stack)
      (APPEND (ht_tex_writes layout stack arr cap)
              (APPEND (ht_ty_writes layout (word_sub stack (word 8))) (ht_tc_writes layout)))`;;

let ht_bf_frame = new_definition
 `ht_bf_frame layout stack arr cap s t <=>
    read RBX t = read RBX s /\ read R12 t = read R12 s /\
    ht_protected (ht_bf_writes layout stack arr cap) s t`;;

let HT_BF_FRAME = prove
 (`!layout stack arr cap s t u.
    ht_bf_changes stack s t /\
    (ht_tex_frame layout stack arr cap t u \/ ht_bf_quick layout stack t u)
    ==> ht_bf_frame layout stack arr cap s u`,
  REWRITE_TAC[ht_tex_frame;ht_bf_quick;ht_bf_frame;ht_bf_writes] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BF_CHANGES) THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;ALL;ALL_APPEND]) THEN
  REWRITE_TAC[ht_protected;ALL;ALL_APPEND] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let ht_bf_site = new_definition
 `ht_bf_site layout a bs tbl ctx tb ws arr cap pc stack rs <=>
    ht_bf_room a bs tbl ctx tb ws pc stack /\
    ht_known_clear layout [ht_bf_area stack] /\
    ALLPAIRS nonoverlapping rs [ht_bf_area stack] /\
    ht_tex_site layout a bs tbl ctx tb ws arr cap (pc+54) stack rs /\
    ht_ty_site layout (pc+1155) 110 (word_sub stack (word 8)) /\
    ht_tc_site layout (pc+59) stack /\
    ALLPAIRS nonoverlapping [(word pc,1843);(stack,8)] (ht_ty_writes layout (word_sub stack (word 8)))`;;

let ht_bfull_spec =
 `!a bs tbl ctx tb ws arr cap pc stack ra layout prior old us vs ds p rs i.
    ht_bf_site layout a bs tbl ctx tb ws arr cap pc stack rs /\
    ht_entries (ht_type_slot prior) us ws /\ prior i Ind /\
    ht_signature ds /\ LENGTH (ht_operators ds) < 2 EXP 64 ==>
    ensures x86
     (\s. ht_bf_entry a bs tbl ctx tb ws arr cap pc stack ra p ds i s /\
          ht_catalog rs prior p (ht_operators ds) s /\
          ht_known prior old layout us vs s)
     (ht_tex_result layout prior old us vs ds bs stack ra)
     (ht_bf_frame layout stack arr cap)`;;

let ht_bf_done_tac =
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_BF_FRAME THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];;

let HT_BFULL_MACHINE = prove
 (ht_bfull_spec,
  REWRITE_TAC[ensures;ht_bf_site] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`;`bs:byte list`;`tbl:int64`;`ctx:int64`;`tb:int64`;`ws:int64 list`;
   `arr:int64`;`cap:num`;`pc:num`;`stack:int64`;`ra:int64`;`p:int64`;`ds:ht_entry list`;`i:num`]
   HT_BF_HEAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "path") ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_BF_CHANGES) THEN
  SUBGOAL_THEN `ht_known prior old layout us vs t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_KNOWN_KEEP THEN MAP_EVERY EXISTS_TAC
     [`s:x86state`;`[ht_bf_area stack]`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REMOVE_THEN "path" (DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [MP_TAC(SPECL [`a:int64`;`bs:byte list`;`tbl:int64`;`ctx:int64`;`tb:int64`;`ws:int64 list`;
      `arr:int64`;`cap:num`;`pc+54`;`stack:int64`;`ra:int64`;ht_chn_layout;
      `prior:num->type->bool`;`old:num->term->bool`;`us:type list`;`vs:term list`;
      `ds:ht_entry list`;`p:int64`;`rs:(int64#num)list`;`i:num`] HT_TYEXTEND_MACHINE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
       [`rs:(int64#num)list`;`[ht_bf_area stack]`;`s:x86state`] THEN
      ASM_REWRITE_TAC[HT_CATALOG_FOOTPRINT];
      ht_bf_done_tac];ALL_TAC] THEN
  MP_TAC(SPECL [`ds:ht_entry list`;`us:type list`;`prior:num->type->bool`;
      `ws:int64 list`;`MAP val (bs:byte list)`;`k:int64`] HT_BKEY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN
    MP_TAC(SPECL [`prior:num->type->bool`;`old:num->term->bool`;ht_chn_layout;
      `us:type list`;`vs:term list`;`t:x86state`;`j:num`] HT_BKEY_SLOT) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ty_site]) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `ty:type` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [ht_chn_layout;`prior:num->type->bool`;`old:num->term->bool`;`us:type list`;
     `vs:term list`;`ds:ht_entry list`;`bs:byte list`;`ty:type`;`k:int64`;
     `pc:num`;`stack:int64`;`ra:int64`] HT_BF_DIRECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [FIRST_ASSUM (SUBST1_TAC o SYM o CONJUNCT1 o GEN_REWRITE_RULE I [ht_tex_site]) THEN
    ASM_REWRITE_TAC[];
    ht_bf_done_tac]);;
