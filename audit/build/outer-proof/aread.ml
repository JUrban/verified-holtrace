(* Read A operands, check the archived witness and pass exactly the
   unconsumed suffix to the bracketed field reader. *)
needs "../outer-proof/descriptor.ml";;
needs "../outer-proof/ahead_store.ml";;

let ht_aread_mc = define_assert_from_elf "ht_aread_mc" "../aread.o"
 ([0x4c;0x8d;0x24;0x37;0x51;0xe8;0x7f;0x00;0x00;0x00;0x59;0x48;
   0x85;0xc0;0x74;0x78;0x4c;0x89;0xe7;0x4c;0x89;0xfe;0x48;0x29;
   0xf7;0x4c;0x89;0xea]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_descriptor_mc)))
  @ [0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_ahead_mc))));;

let HT_AREAD_EXEC = X86_MK_EXEC_RULE ht_aread_mc;;
let HT_AR_AHEAD_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_aread_mc ht_ahead_mc 137;;
let HT_AR_DS_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_aread_mc ht_descriptor_mc 28;;

let HT_AR_SUFFIX = prove
 (`!n m count bs u j i rest.
    ht_decode_trio n m count (MAP val (bs:byte list)) = SOME(u,j,i,rest) ==>
    ?prefix zs. bs = APPEND prefix zs /\ rest = MAP val zs`,
  REWRITE_TAC[HT_DECODE_TRIO] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  let split h p =
    MP_TAC (MATCH_MP HT_INDEX_TRAIL (REWRITE_RULE[HT_READ_INDEX] (MATCH_MP HT_AH_INDEX (ASSUME h)))) THEN
    DISCH_THEN(X_CHOOSE_THEN p ASSUME_TAC) in
  split `ht_abs_index n (MAP val (bs:byte list)) u us` `xs:num list` THEN
  split `ht_abs_index m us j vs` `ys:num list` THEN
  split `ht_abs_index count vs i rest` `ts:num list` THEN
  MATCH_MP_TAC HT_MAP_TRAIL THEN EXISTS_TAC `APPEND xs (APPEND ys (ts:num list))` THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC]);;

let ht_ar_top = new_definition
 `ht_ar_top stack = word_sub stack (word 16):int64`;;

let ht_ar_room = new_definition
 `ht_ar_room pc stack a bs tbl ctx buf k <=>
    LENGTH (bs:byte list) < 2 EXP 64 - 1 /\ k <= 2 EXP 60 /\
    ALL (nonoverlapping (word_sub stack (word 88):int64,88))
      [(word pc:int64,692);(a:int64,LENGTH bs);(tbl,512);(ctx,216)] /\
    ALL (nonoverlapping (buf:int64,16*k))
      [(word pc,692);(a,LENGTH bs);(word_sub stack (word 88),96)]`;;

let ht_ar_entry = new_definition
 `ht_ar_entry pc stack ra a bs tbl ctx buf k nt nm nth s <=>
    bytes_loaded s (word pc) ht_aread_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = ctx /\ read R13 s = buf /\ read RCX s = word k /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\
    read (memory :> bytes64 (word_add ctx (word 104))) s = word nt /\
    read (memory :> bytes64 (word_add ctx (word 128))) s = word nm /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word nth /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
    ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s`;;

let ht_ar_link = new_definition
 `ht_ar_link pc stack ra a bs buf k s <=>
    bytes_loaded s (word pc) ht_aread_mc /\
    read (memory :> bytes64 stack) s = ra /\
    read (memory :> bytes64 (word_sub stack (word 8))) s = word k /\
    read R12 s = word_add a (word(LENGTH bs)) /\ read R13 s = buf /\ ht_input s a bs`;;

let ht_ar_push = new_definition
 `ht_ar_push stack =
    MAYCHANGE [RIP;RSP;R12] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
               memory :> bytes64 (word_sub stack (word 16))]`;;

let HT_AR_PUSH_KEEP = prove
 (`!stack s t. ht_ar_push stack s t ==>
    read RBX t = read RBX s /\ read R13 t = read R13 s /\
    ht_protected [(ht_ar_top stack,16)] s t`,
  REWRITE_TAC[ht_ar_push;ht_ar_top] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let ht_ar_push_spec =
 `!pc stack ra a bs tbl ctx buf k nt nm nth.
    ht_ar_room pc stack a bs tbl ctx buf k ==>
    ensures x86
     (\s. ht_ar_entry pc stack ra a bs tbl ctx buf k nt nm nth s)
     (\s. ht_ar_link pc stack ra a bs buf k s /\
          bytes_loaded s (word(pc+137)) ht_ahead_mc /\ read RIP s = word(pc+137) /\
          read RSP s = ht_ar_top stack /\ read (memory :> bytes64 (ht_ar_top stack)) s = word(pc+10) /\
          read RBX s = ctx /\ read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add ctx (word 104))) s = word nt /\
          read (memory :> bytes64 (word_add ctx (word 128))) s = word nm /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word nth /\
          read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
          ht_digits tbl s /\ ht_shorts tbl s)
     (ht_ar_push stack)`;;

let HT_AR_PUSH = prove
 (ht_ar_push_spec,
  REWRITE_TAC[ht_ar_room;ht_ar_entry;ht_ar_link;ht_ar_top;ht_ar_push;ALL;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_AREAD_EXEC [1;2] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_AREAD_EXEC [3] THEN HT_PAIR_STACK_TAC THEN ENSURES_FINAL_STATE_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AR_AHEAD_BYTES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let HT_AR_LINK_KEEP = prove
 (`!pc stack ra a bs tbl ctx buf k s t.
    ht_ar_room pc stack a bs tbl ctx buf k /\ ht_ar_link pc stack ra a bs buf k s /\
    ht_ah_keep (ht_ar_top stack) s t ==> ht_ar_link pc stack ra a bs buf k t`,
  REWRITE_TAC[ht_ar_room;ht_ar_link;ht_ah_keep;ht_claim_regs;ht_ar_top;ht_ah_area;ALL;
              bytes_loaded;GSYM ht_input] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let ws = `[(word_sub (word_sub stack (word 16)) (word 72):int64,72)]` in
  MAP_EVERY (fun ptr ->
    MP_TAC(SPECL [ws;`s:x86state`;`t:x86state`;ptr;`8`] HT_PROTECTED_WORDS) THEN
    ASM_REWRITE_TAC[ALL;ht_same_words] THEN ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES;LE_REFL] THEN
    DISCH_TAC) [`stack:int64`;`word_sub stack (word 8):int64`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [ws;`s:x86state`] THEN
  ASM_REWRITE_TAC[ALL;fst HT_AREAD_EXEC] THEN NONOVERLAPPING_TAC);;

let ht_ar_route = new_definition
 `ht_ar_route =
    MAYCHANGE [RIP;RSP;RDI;RSI;RDX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_AR_ROUTE_KEEP = prove
 (`!s t. ht_ar_route s t ==> read memory t = read memory s /\ read RBX t = read RBX s /\
    read R13 t = read R13 s /\ read RBP t = read RBP s /\ read R14 t = read R14 s`,
  REWRITE_TAC[ht_ar_route] THEN HT_READ_FRAME_TAC);;

let HT_AR_FAIL = prove
 (`!pc stack ra.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_aread_mc /\ read RIP s = word(pc+10) /\
          read RSP s = word_add (ht_ar_top stack) (word 8) /\
          read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. ht_tyr_bad stack ra s)
     ht_ar_route`,
  REWRITE_TAC[ht_ar_route;ht_tyr_bad;ht_ar_top;SOME_FLAGS] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN HT_PAIR_STACK_TAC THEN X86_STEPS_TAC HT_AREAD_EXEC [1] THEN
  HT_PAIR_STACK_TAC THEN X86_STEPS_TAC HT_AREAD_EXEC [2;3;4] THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[]);;

let ht_ar_switch_spec =
 `!pc stack ra a prefix zs buf k.
    ensures x86
     (\s. ht_ar_link pc stack ra a (APPEND prefix zs) buf k s /\ read RIP s = word(pc+10) /\
          read RSP s = word_add (ht_ar_top stack) (word 8) /\
          read RAX s = word 1 /\ read R15 s = word(LENGTH zs))
     (\s. bytes_loaded s (word(pc+28)) ht_descriptor_mc /\ read RIP s = word(pc+28) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = word_add a (word(LENGTH prefix)) /\ read RSI s = word(LENGTH zs) /\
          read RDX s = buf /\ read RCX s = word k /\
          ht_input s (word_add a (word(LENGTH prefix))) zs)
     ht_ar_route`;;

let HT_AR_SWITCH = prove
 (ht_ar_switch_spec,
  REWRITE_TAC[ht_ar_route;ht_ar_link;ht_ar_top;SOME_FLAGS;HT_INPUT_APPEND;ht_input] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN HT_PAIR_STACK_TAC THEN X86_STEPS_TAC HT_AREAD_EXEC [1] THEN
  HT_PAIR_STACK_TAC THEN X86_STEPS_TAC HT_AREAD_EXEC (2--7) THEN ENSURES_FINAL_STATE_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AR_DS_BYTES) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;WORD_ADD] THEN CONV_TAC WORD_RULE);;

let HT_AR_ROOM = prove
 (`!pc stack a prefix zs tbl ctx buf k.
    ht_ar_room pc stack a (APPEND prefix zs) tbl ctx buf k ==>
    ht_ds_site (pc+28) stack (word_add a (word(LENGTH prefix))) zs buf k`,
  REWRITE_TAC[ht_ar_room;ht_ds_site;ALL;LENGTH_APPEND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST [NONOVERLAPPING_TAC; ASM_ARITH_TAC]);;

let ht_ar_tail = new_definition
 `ht_ar_tail stack buf k s t <=>
    read RBX t = read RBX s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read RBP t = read RBP s /\
    ht_protected (ht_ds_writes stack buf k) s t`;;

let HT_AR_TAIL = prove
 (`!stack buf k s t u. ht_ar_route s t /\ ht_ds_frame stack buf k t u
    ==> ht_ar_tail stack buf k s u`,
  REWRITE_TAC[ht_ar_tail;ht_ds_frame;ht_protected;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AR_ROUTE_KEEP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let ht_ar_result = new_definition
 `ht_ar_result stack ra a bs buf k tys tms db s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ ?u j i prefix zs ty p w fields.
       bs = APPEND prefix (CONS (word 93:byte) zs) /\
       ht_decode_trio (LENGTH tys) (LENGTH tms) (LENGTH db) (MAP val bs) =
           SOME(u,j,i,CONS 93 (MAP val zs)) /\
       ht_slot (tys:type list) u ty /\ ht_slot tms j p /\ ht_slot (db:(term list#term)list) i ([],Comb p w) /\
       ht_descriptor (CONS 93 (MAP val zs)) = SOME fields /\
       ht_ds_rows (word_add a (word(SUC(LENGTH prefix)))) zs fields buf s /\
       3 <= LENGTH fields /\ LENGTH fields <= k /\
       read R14 s = word u /\ read RBP s = word j /\ read RAX s = word(LENGTH fields))`;;

let ht_ar_finish_spec =
 `!pc stack ra a bs tbl ctx buf k tys tms db.
    ht_ar_room pc stack a bs tbl ctx buf k ==>
    ensures x86
     (\s. ht_ar_link pc stack ra a bs buf k s /\
          ht_ah_result (ht_ar_top stack) (word(pc+10)) tys tms db (MAP val bs) s)
     (ht_ar_result stack ra a bs buf k tys tms db)
     (ht_ar_tail stack buf k)`;;

let HT_AR_FINISH = prove
 (ht_ar_finish_spec,
  REWRITE_TAC[ensures;ht_ah_result] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ar_link]) THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_AR_FAIL) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tyr_bad])
      (STRIP_ASSUME_TAC o MATCH_MP HT_AR_ROUTE_KEEP)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[ht_ar_result;ht_ar_tail;ht_protected;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  FIRST_ASSUM (X_CHOOSE_THEN `prefix:byte list` (X_CHOOSE_THEN `xs:byte list`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC)) o MATCH_MP HT_AR_SUFFIX) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`a:int64`;`prefix:byte list`;
                      `xs:byte list`;`buf:int64`;`k:num`] HT_AR_SWITCH) THENL
   [ASM_REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (HT_CHAIN_TAC o SPEC `ra:int64` o MATCH_MP HT_DESCRIPTOR_MACHINE o MATCH_MP HT_AR_ROOM) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_ar_tail stack buf k s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AR_TAIL THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ar_tail]) THEN
  REWRITE_TAC[ht_ds_result] THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ar_result] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`u:num`;`j:num`;`i:num`;`prefix:byte list`;
      `zs:byte list`;`ty:type`;`p:term`;`w:term`;`names:string list`] THEN
  UNDISCH_THEN `(xs:byte list) = CONS (word 93) zs` SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[MAP;WORD_REDUCE_CONV `val(word 93:byte)`;
     ADD1;WORD_ADD;WORD_ADD_ASSOC]) THEN
  ASM_REWRITE_TAC[MAP;WORD_REDUCE_CONV `val(word 93:byte)`;ADD1;WORD_ADD;WORD_ADD_ASSOC]);;

let ht_ar_writes = new_definition
 `ht_ar_writes stack buf k = [(word_sub stack (word 88):int64,88);(buf:int64,16*k)]`;;

let ht_ar_frame = new_definition
 `ht_ar_frame stack buf k s t <=>
    read RBX t = read RBX s /\ read R13 t = read R13 s /\
    ht_protected (ht_ar_writes stack buf k) s t`;;

let HT_AR_FRAME = prove
 (`!stack buf k s t u v.
    ht_ar_push stack s t /\ ht_ah_keep (ht_ar_top stack) t u /\ ht_ar_tail stack buf k u v
    ==> ht_ar_frame stack buf k s v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AR_PUSH_KEEP) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_ar_tail;ht_ah_keep;ht_claim_regs;ht_protected;ht_ar_top;
    ht_ah_area;ht_ds_writes;ALL]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ht_ar_frame;ht_ar_writes;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `read (memory :> bytes(a,n)) u` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `read (memory :> bytes(a,n)) t` THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC);;

let HT_AR_STORES = prove
 (`!stack layout cells ends room limit tys tms db s t.
    ALLPAIRS nonoverlapping
      (APPEND (ht_regions layout) (ht_proof_regions (FST layout) cells ends room limit))
      [(ht_ar_top stack,16)] /\
    ht_ar_push stack s t /\ ht_decls layout tys tms s /\
    ht_proof_store (FST layout) cells ends room limit tms db s ==>
    ht_decls layout tys tms t /\ ht_proof_store (FST layout) cells ends room limit tms db t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AR_PUSH_KEEP) THEN
  W(fun (_,goal) ->
    let prop = mk_abs(`t:x86state`,goal) in
    let rs = vsubst [ht_chn_layout,mk_var("layout",type_of ht_layout_tm)]
      `APPEND (ht_regions layout) (ht_proof_regions (FST layout) cells ends room limit)` in
    MATCH_MP_TAC (BETA_RULE(ISPECL [rs;`[(ht_ar_top stack,16)]`;prop;`s:x86state`;`t:x86state`]
      HT_FRAME))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_FOOTPRINT_AND THEN
  REWRITE_TAC[ETA_AX;HT_DECLS_FOOTPRINT;HT_STORE_FOOTPRINT]);;

let ht_aread_spec =
 `!region:A->int64#num. !names live scratch pc stack ra a bs tbl ctx layout cells ends room limit
      tys tms db buf k.
    ht_ar_room pc stack a bs tbl ctx buf k /\
    LENGTH tys < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\ LENGTH db < 2 EXP 64 /\
    ctx = FST layout /\ ht_space layout /\
    ht_ah_separate region names live scratch (ht_ar_top stack) layout cells ends room limit /\
    ALLPAIRS nonoverlapping
      (APPEND (ht_regions layout) (ht_proof_regions (FST layout) cells ends room limit))
      [(ht_ar_top stack,16)] ==>
    ensures x86
     (\s. ht_ar_entry pc stack ra a bs tbl ctx buf k (LENGTH tys) (LENGTH tms) (LENGTH db) s /\
          ht_decls layout tys tms s /\ ht_proof_store (FST layout) cells ends room limit tms db s)
     (ht_ar_result stack ra a bs buf k tys tms db)
     (ht_ar_frame stack buf k)`;;

let HT_AREAD_MACHINE = prove
 (ht_aread_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`a:int64`;`bs:byte list`;`tbl:int64`;
    `ctx:int64`;`buf:int64`;`k:num`;`LENGTH(tys:type list)`;`LENGTH(tms:term list)`;
    `LENGTH(db:(term list#term)list)`] HT_AR_PUSH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`region:A->int64#num`;`names:A list`;`live:A list`;`scratch:A`;
    `pc+137`;`ht_ar_top stack`;`word(pc+10):int64`;`a:int64`;`bs:byte list`;
    `tbl:int64`;`ctx:int64`;ht_chn_layout;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;
    `tys:type list`;`tms:term list`;`db:(term list#term)list`] HT_AHEAD_MACHINE) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o GEN_REWRITE_RULE I [ht_ar_room]) THEN
    ASM_REWRITE_TAC[ALL;ht_ah_area;ht_ar_top] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    DISCH_THEN HT_CHAIN_TAC] THENL
   [MP_TAC(SPEC_ALL HT_AR_STORES) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_ar_link]) THEN
    FIRST_ASSUM (fun h -> if lhs(concl h) = `ctx:int64` then
      REWRITE_TAC[h] THEN RULE_ASSUM_TAC(REWRITE_RULE[h]) else failwith "context") THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`a:int64`;`bs:byte list`;`tbl:int64`;
    `ctx:int64`;`buf:int64`;`k:num`;`tys:type list`;`tms:term list`;
    `db:(term list#term)list`] HT_AR_FINISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_AR_LINK_KEEP THEN
    MAP_EVERY EXISTS_TAC [`tbl:int64`;`ctx:int64`;`t:x86state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_AR_FRAME THEN MAP_EVERY EXISTS_TAC [`t:x86state`;`u:x86state`] THEN
  ASM_REWRITE_TAC[]);;
