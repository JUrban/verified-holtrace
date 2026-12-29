(* Resolve type parameters into a scratch array. The operator name
   remains unconsumed. Extend the caller's initialized prefix in place. *)
needs "../outer-proof/series.ml";;
needs "../outer-proof/tychain.ml";;
needs "../../proof/full_parse.ml";;

let ht_typaram_mc = define_assert_from_elf "ht_typaram_mc" "../typaram.o"
 ([0x4d;0x85;0xff;0x74;0x34;0x48;0x8b;0x93;0x90;0x00;0x00;0x00;
   0x48;0x8b;0x4b;0x68;0xe8;0x2d;0x00;0x00;0x00;0x48;0x83;0xfa;
   0xff;0x74;0x24;0x48;0x8b;0x4b;0x60;0x48;0x8b;0x04;0xc1;0x48;
   0x89;0x45;0x00;0x48;0x83;0xc5;0x08;0x48;0x89;0xd6;0x4c;0x89;
   0xf7;0x48;0x29;0xf7;0x49;0xff;0xcf;0xeb;0xc7;0xb8;0x01;0x00;
   0x00;0x00;0xc3;0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_slot_mc))));;

let HT_TYPARAM_EXEC = X86_MK_EXEC_RULE ht_typaram_mc;;
let ht_param_words = new_recursive_definition num_RECURSION
 `(ht_param_words ws 0 args = SOME([]:int64 list,args:num list)) /\
  (ht_param_words ws (SUC n) args =
     ht_bind (ht_read_index (LENGTH ws) args) (\q.
     ht_bind (ht_param_words ws n (SND q)) (\r.
       SOME(CONS (EL (FST q) ws) (FST r),SND r))))`;;

let ht_tp_frame = new_definition
 `ht_tp_frame arr cap stack =
    (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;RDI;RSI;R8;R9;R10;R11;RBP;R15] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                memory :> bytes64 (word_sub stack (word 16));
                memory :> bytes64 (word_sub stack (word 24))] ,,
     MAYCHANGE [memory :> bytes(arr,8*cap)])`;;

let ht_tp_room = new_definition
 `ht_tp_room a bs tbl ctx tb ws n arr cap acc pc stack <=>
    LENGTH (bs:byte list) < 2 EXP 64 - 1 /\ LENGTH (ws:int64 list) <= 2 EXP 61 /\
    LENGTH (acc:int64 list) + n <= cap /\ cap <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 24):int64,24))
      [(word pc:int64,LENGTH ht_typaram_mc);(a,LENGTH bs);(tbl,512);(ctx,152);(tb,8*LENGTH ws)] /\
    ALL (nonoverlapping (arr:int64,8*cap))
      [(word pc,LENGTH ht_typaram_mc);(a,LENGTH bs);(tbl,512);(ctx,152);(tb,8*LENGTH ws);
       (word_sub stack (word 24),32)]`;;

let ht_tp_ready = new_definition
 `ht_tp_ready a bs tbl ctx tb ws n arr acc pc stack ra s <=>
    bytes_loaded s (word pc) ht_typaram_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RBX s = ctx /\
    read R14 s = word_add a (word(LENGTH bs)) /\ read RBP s = word_add arr (word(8*LENGTH acc)) /\
    read R15 s = word n /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
    read (memory :> bytes64 (word_add ctx (word 104))) s = word(LENGTH ws) /\
    read (memory :> bytes64 (word_add ctx (word 96))) s = tb /\
    ht_arena tb ws s /\ ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena arr acc s`;;

let ht_tp_result = new_recursive_definition option_RECURSION
 `(ht_tp_result arr acc endp NONE s <=> read RAX s = word 0) /\
  (ht_tp_result arr acc endp (SOME (p:int64 list#num list)) s <=>
     read RAX s = word 1 /\ read RSI s = word(LENGTH(SND p)) /\
     read RDI s = word_sub endp (word(LENGTH(SND p))) /\
     ht_arena arr (APPEND (REVERSE (FST p)) acc) s)`;;

let ht_tp_spec =
 `!n bs a tbl ctx tb ws arr cap acc pc stack ra.
    ht_tp_room a bs tbl ctx tb ws n arr cap acc pc stack
    ==> ensures x86 (\s. ht_tp_ready a bs tbl ctx tb ws n arr acc pc stack ra s)
         (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
              ht_tp_result arr acc (word_add a (word(LENGTH bs)))
                  (ht_param_words ws n (MAP val bs)) s)
         (ht_tp_frame arr cap stack)`;;

let HT_TP_ENTER_TAC =
  REWRITE_TAC[ht_tp_room;ht_tp_ready;ht_tp_frame;ALL;fst HT_TYPARAM_EXEC;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0";;

let ht_tp_case n guard =
  let vs,b = strip_forall (subst [n,`n:num`] (snd(dest_forall ht_tp_spec))) in
  let pre,post = dest_imp b in
  list_mk_forall(frees n @ vs,mk_imp(mk_conj(pre,guard),post));;

let HT_TP_ZERO = prove
 (ht_tp_case `0` `T`,
  REWRITE_TAC[] THEN HT_TP_ENTER_TAC THEN X86_STEPS_TAC HT_TYPARAM_EXEC (1--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ht_param_words;ht_tp_result;REVERSE;
     APPEND;LENGTH_MAP;ht_arena] THEN CONV_TAC WORD_RULE);;

let HT_TP_SLOT_TAC =
  SUBGOAL_THEN `~(val(word(SUC n):int64) = 0) /\ LENGTH(ws:int64 list) < 2 EXP 64`
   STRIP_ASSUME_TAC THENL
    [SUBGOAL_THEN `SUC n < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
     ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;NOT_SUC] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_TYPARAM_EXEC (1--5) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_typaram_mc,HT_TYPARAM_EXEC,66,ht_slot_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] HT_SLOT_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`LENGTH(ws:int64 list)`;
    `pc+66`;`word_sub stack (word 8):int64`;`word(pc+21):int64`] 6 THEN
  HT_PAIR_STACK_TAC;;

let HT_TP_INVALID = prove
 (ht_tp_case `SUC n` `ht_read_index (LENGTH (ws:int64 list)) (MAP val (bs:byte list)) = NONE`,
  HT_TP_ENTER_TAC THEN HT_TP_SLOT_TAC THEN
  UNDISCH_TAC `ht_id_result (ht_decode_slot (LENGTH (ws:int64 list)) (MAP val (bs:byte list))) s6` THEN
  ASM_REWRITE_TAC[ht_decode_slot;ht_bind;ht_id_result] THEN DISCH_TAC THEN
  X86_STEPS_TAC HT_TYPARAM_EXEC (7--10) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ht_param_words;ht_bind;ht_tp_result]);;

let ht_tp_next =
 `!n bs a tbl ctx tb ws arr cap acc pc stack ra ds zs i.
    ht_tp_room a bs tbl ctx tb ws (SUC n) arr cap acc pc stack /\
    bs = APPEND ds zs /\ ht_read_index (LENGTH ws) (MAP val bs) = SOME(i,MAP val zs)
    ==> ensures x86 (\s. ht_tp_ready a bs tbl ctx tb ws (SUC n) arr acc pc stack ra s)
         (\s. ht_tp_ready (word_add a (word(LENGTH ds))) zs tbl ctx tb ws n arr
                 (CONS (EL i ws) acc) pc stack ra s)
         (ht_tp_frame arr cap stack)`;;

let HT_TP_NEXT = prove
 (ht_tp_next,
  REWRITE_TAC[ht_tp_ready;HT_ARENA_CONS] THEN HT_TP_ENTER_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_INDEX o REWRITE_RULE[HT_READ_INDEX]) THEN
  UNDISCH_THEN `(bs:byte list) = APPEND ds zs`
    (fun h -> HT_TP_SLOT_TAC THEN ASSUME_TAC h) THEN
  UNDISCH_THEN `(bs:byte list) = APPEND ds zs` (fun h ->
   UNDISCH_TAC `ht_id_result (ht_decode_slot (LENGTH (ws:int64 list)) (MAP val (bs:byte list))) s6` THEN
   ASM_REWRITE_TAC[ht_decode_slot;ht_bind;ht_id_result;LENGTH_MAP;FST;SND] THEN
   STRIP_TAC THEN ASSUME_TAC h) THEN
  X86_STEPS_TAC HT_TYPARAM_EXEC [7] THEN
  SUBGOAL_THEN
   `~(val(word_sub (word(LENGTH(zs:byte list))) (word 18446744073709551615):int64) = 0)`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [UNDISCH_TAC `LENGTH (bs:byte list) < 2 EXP 64 - 1` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN DISCH_TAC THEN
    SUBGOAL_THEN `LENGTH(zs:byte list) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `val(word(LENGTH (ws:int64 list)-1-i):int64) = LENGTH ws-1-i` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add tb (word(8*(LENGTH ws-1-i))))) s7 =
                EL i (ws:int64 list)` ASSUME_TAC THENL
   [FIRST_ASSUM (fun h -> MATCH_ACCEPT_TAC (MATCH_MP (SPEC `i:num` h)
     (ASSUME `i < LENGTH(ws:int64 list)`)));ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (acc:int64 list) < cap` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_TYPARAM_EXEC (8--17) THEN ENSURES_FINAL_STATE_TAC THEN
  SUBGOAL_THEN
   `ht_input s17 (word_add a (word(LENGTH (ds:byte list)))) (zs:byte list)`
   (ASSUME_TAC o REWRITE_RULE[ht_input]) THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH (bs:byte list))) s17 = bs` THEN
    ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH;LENGTH_APPEND;ADD1;WORD_ADD] THEN CONV_TAC WORD_RULE);;

let HT_TP_DROP = prove
 (`!ds zs a tbl ctx tb ws n arr cap acc pc stack x.
    ht_tp_room a (APPEND ds zs) tbl ctx tb ws (SUC n) arr cap acc pc stack
    ==> ht_tp_room (word_add a (word(LENGTH ds))) zs tbl ctx tb ws n arr cap (CONS x acc) pc stack`,
  REWRITE_TAC[ht_tp_room;ALL;LENGTH_APPEND;LENGTH] THEN
  REPEAT STRIP_TAC THEN FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;ASM_ARITH_TAC;NONOVERLAPPING_TAC]);;

let HT_TP_SHIFT = prove
 (`!p x arr acc endp s.
    ht_tp_result arr acc endp (ht_bind p (\r. SOME(CONS x (FST r),SND r))) s <=>
    ht_tp_result arr (CONS x acc) endp p s`,
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[ht_tp_result;ht_bind;REVERSE;GSYM APPEND_ASSOC;APPEND]);;

let HT_TYPARAM_LOOP = prove
 (ht_tp_spec,
  INDUCT_TAC THENL [REWRITE_TAC[] THEN MATCH_ACCEPT_TAC (REWRITE_RULE[] HT_TP_ZERO);ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ht_read_index (LENGTH (ws:int64 list)) (MAP val (bs:byte list))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `ys:num list` ASSUME_TAC))) THENL
   [MATCH_MP_TAC HT_TP_INVALID THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (X_CHOOSE_THEN `ds:byte list`
    (X_CHOOSE_THEN `zs:byte list` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
     o MATCH_MP HT_READ_TRAIL) THEN
  MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
  EXISTS_TAC `\s. ht_tp_ready (word_add a (word(LENGTH (ds:byte list)))) (zs:byte list)
                   tbl ctx tb ws n arr (CONS (EL i ws) acc) pc stack ra s` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_tp_frame;SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;
    MATCH_MP_TAC HT_TP_NEXT THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_THEN `(bs:byte list) = APPEND ds zs` (fun h ->
   ASM_REWRITE_TAC[ht_param_words;ht_bind;HT_TP_SHIFT] THEN
   REWRITE_TAC[h;LENGTH_APPEND;WORD_ADD;WORD_ADD_ASSOC] THEN ASSUME_TAC h) THEN
  FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC HT_TP_DROP THEN ASM_MESON_TAC[]);;

let HT_PARAM_WORDS = prove
 (`!n prior tys ws args ids rest.
    ht_entries (ht_type_slot prior) tys ws /\
    ht_param_words ws n args = SOME(ids,rest)
    ==> ?xs:(num#type)list.
          LENGTH xs = n /\ ALL (\p. prior (FST p) (SND p)) xs /\
          ids = MAP (\p. word(FST p)) xs /\
          ht_read_parameters tys n args = SOME(MAP SND xs,rest)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ht_param_words;option_INJ;PAIR_EQ;ht_read_parameters] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `[]:(num#type)list` THEN
    ASM_REWRITE_TAC[LENGTH;MAP;ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_param_words;HT_BIND;EXISTS_PAIR_THM;FST;SND;option_INJ;PAIR_EQ] THEN
  STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun ih ->
   FIRST_ASSUM (fun e -> MP_TAC (MATCH_MP ih (CONJ e h))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:(num#type)list` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV (SPEC_ALL ht_entries))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_INDEX o REWRITE_RULE[HT_READ_INDEX]) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `LENGTH(ws:int64 list) = LENGTH(tys:type list)`;
     ASSUME `(p2':num list) = rest`]) THEN
  FIRST_ASSUM (fun th -> MP_TAC (MATCH_MP th (ASSUME `p1 < LENGTH(tys:type list)`))) THEN
  REWRITE_TAC[ht_type_slot] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `CONS (j:num,EL p1 (tys:type list)) xs` THEN
  ASM_REWRITE_TAC[ALL;LENGTH;MAP;FST;SND;ht_read_parameters;ht_bind] THEN ASM_MESON_TAC[]);;

let ht_tp_ok = new_definition
 `ht_tp_ok arr prior tys n args endp s <=>
    read RAX s = word 0 \/
    ?xs:(num#type)list. ?rest.
      read RAX s = word 1 /\ read RSI s = word(LENGTH rest) /\
      read RDI s = word_sub endp (word(LENGTH rest)) /\
      LENGTH xs = n /\ ALL (\p. prior (FST p) (SND p)) xs /\
      ht_read_parameters tys n args = SOME(MAP SND xs,rest) /\
      ht_arena arr (MAP (\p. word(FST p)) (REVERSE xs)) s`;;

let HT_TYPARAM_MACHINE = prove
 (`!n bs a tbl ctx tb ws arr cap pc stack ra prior tys.
    ht_tp_room a bs tbl ctx tb ws n arr cap [] pc stack /\
    ht_entries (ht_type_slot prior) tys ws
    ==> ensures x86 (\s. ht_tp_ready a bs tbl ctx tb ws n arr [] pc stack ra s)
         (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
              ht_tp_ok arr prior tys n (MAP val bs) (word_add a (word(LENGTH bs))) s)
         (ht_tp_frame arr cap stack)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_tp_result arr [] (word_add a (word(LENGTH (bs:byte list))))
                  (ht_param_words ws n (MAP val bs)) s` THEN
  CONJ_TAC THENL [ALL_TAC;MATCH_MP_TAC HT_TYPARAM_LOOP THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPEC `ht_param_words ws n (MAP val (bs:byte list))` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_tp_result;ht_tp_ok;FST;SND;APPEND_NIL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun e ->
    MP_TAC (MATCH_MP HT_PARAM_WORDS (CONJ e h)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:(num#type)list` STRIP_ASSUME_TAC) THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`xs:(num#type)list`;`p2:num list`] THEN
  ASM_REWRITE_TAC[GSYM MAP_REVERSE] THEN ASM_MESON_TAC[]);;

let HT_ARENA_PREFIX = prove
 (`!xs ys arr s.
    ht_arena (word_add arr (word(8*LENGTH ys))) xs s /\ ht_arena arr ys s
    ==> ht_arena arr (APPEND xs ys) s`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;HT_ARENA_CONS;LENGTH_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN
    ASM_REWRITE_TAC[LEFT_ADD_DISTRIB;WORD_ADD;WORD_ADD_ASSOC];
    ASM_MESON_TAC[]]);;

let HT_TP_ALL_REVERSE = prove
 (`!P:A->bool. !xs. ALL P (REVERSE xs) <=> ALL P xs`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL;REVERSE;ALL_APPEND] THEN MESON_TAC[]);;

let HT_TP_CONSTRUCTOR = prove
 (`!prior tys n args endp arr s i j k.
    ht_tp_ok (word_add arr (word 16)) prior tys n args endp s /\
    ~(read RAX s = word 0) /\ prior i Ind /\ prior j (ht_stamp k) /\
    read (memory :> bytes64 arr) s = word i /\
    read (memory :> bytes64 (word_add arr (word 8))) s = word j
    ==> ?xs:(num#type)list. ?rest.
        read RDI s = word_sub endp (word(LENGTH rest)) /\
        read RSI s = word(LENGTH rest) /\ LENGTH xs = n /\
        ht_read_parameters tys n args = SOME(MAP SND xs,rest) /\
        let rows = REVERSE (CONS (i,Ind) (CONS (j,ht_stamp k) xs)) in
        ALL (\p. prior (FST p) (SND p)) rows /\
        ht_arena arr (MAP (\p. word(FST p)) rows) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tp_ok;LET_DEF;LET_END_DEF] THEN STRIP_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`xs:(num#type)list`;`rest:num list`] THEN
  ASM_REWRITE_TAC[REVERSE;ALL_APPEND;ALL;HT_TP_ALL_REVERSE;MAP_APPEND;MAP;FST;SND;GSYM APPEND_ASSOC;APPEND] THEN
  MATCH_MP_TAC HT_ARENA_PREFIX THEN
  REWRITE_TAC[HT_ARENA_CONS;LENGTH;MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[ht_arena;LENGTH;LT]);;
