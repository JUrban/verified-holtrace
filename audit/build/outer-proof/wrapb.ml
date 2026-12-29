(* The b wrapper reads the shared layout and commits both counts. *)
needs "../outer-proof/dispatch.ml";;

let HT_WRAPB_EXEC = X86_MK_EXEC_RULE ht_wrapb_mc;;

let ht_type_fields = new_definition
 `ht_type_fields ctx base cap tbl slots limit nk nw s <=>
    read (memory :> bytes64 (word_add ctx (word 32))) s = base /\
    read (memory :> bytes64 (word_add ctx (word 40))) s = word nk /\
    read (memory :> bytes64 (word_add ctx (word 48))) s = word cap /\
    read (memory :> bytes64 (word_add ctx (word 56))) s = tbl /\
    read (memory :> bytes64 (word_add ctx (word 96))) s = slots /\
    read (memory :> bytes64 (word_add ctx (word 104))) s = word nw /\
    read (memory :> bytes64 (word_add ctx (word 112))) s = word limit`;;

let ht_type_commit = new_definition
 `ht_type_commit names types us ty ctx base cap tbl slots limit s <=>
    ?types' ks' ws'.
       LENGTH ws' <= limit /\
       ht_dictionary (ht_hash cap) cap base tbl (2 EXP 28) ks' s /\
       ht_graph (ht_tykey names) types' ks' /\ types' (val(read RAX s)) ty /\
       (!i x. types i x ==> types' i x) /\
       ht_arena slots ws' s /\ ht_entries (ht_type_slot types') (CONS ty us) ws' /\
       ht_type_fields ctx base cap tbl slots limit (LENGTH ks') (LENGTH ws') s`;;

let ht_wrapb_spec =
 `!names types us ks bs a classes base cap tbl slots ws limit ctx pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\
    ht_entries (ht_type_slot types) us ws /\ LENGTH bs < 2 EXP 64 - 1 /\
    LENGTH ks <= cap /\ cap < 2 EXP 31 /\ LENGTH ws <= limit /\ limit <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 144),144))
      [(word pc,LENGTH ht_wrapb_mc);(a,LENGTH bs);(classes,512);(ctx,152)] /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALL (nonoverlapping (slots,8*limit)) [(base,16*cap);(tbl,8*(2 EXP 28))] /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_wrapb_mc);(word_sub stack (word 144),152)]
      [(base,16*cap);(tbl,8*(2 EXP 28));(slots,8*limit);(ctx,152)] /\
    ALL (nonoverlapping (ctx,152)) [(base,16*cap);(tbl,8*(2 EXP 28));(slots,8*limit)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_wrapb_mc /\
           read RIP s = word pc /\ read RSP s = stack /\ read RBX s = ctx /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs)] s /\
           read (memory :> bytes64 (word_add ctx (word 144))) s = classes /\
           ht_type_fields ctx base cap tbl slots limit (LENGTH ks) (LENGTH ws) s /\
           ht_input s a bs /\ ht_digits classes s /\ ht_shorts classes s /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 28) s /\
           ht_arena slots ws s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/
            ?ty. ht_read_tyline us (CONS 98 (MAP val bs)) = SOME ty /\
                 ht_type_commit names types us ty ctx base cap tbl slots limit s))
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 144),144);
                  memory :> bytes(base,16*cap);memory :> bytes(tbl,8*(2 EXP 28));
                  memory :> bytes(slots,8*limit)] ,,
       MAYCHANGE [memory :> bytes64 (word_add ctx (word 40));
                  memory :> bytes64 (word_add ctx (word 104))])`;;

let ht_wrap_offset i j =
  let m = mk_small_numeral (8*i) and n = mk_small_numeral (8*j) in
  WORD_RULE (vsubst [m,`m:num`;n,`n:num`;mk_small_numeral(8*(i-j)),`r:num`]
    `word_add (word_sub s (word m)) (word n):int64 = word_sub s (word r)`);;

let HT_WRAP_STACK_TAC =
  RULE_ASSUM_TAC (REWRITE_RULE
    [WORD_RULE `word_sub (word_sub s (word n)) (word m):int64 = word_sub s (word(n+m))`]) THEN
  RULE_ASSUM_TAC (CONV_RULE (ONCE_DEPTH_CONV NUM_ADD_CONV));;

let ht_wrap_push_tac exec n =
  EVERY(map (fun i -> X86_STEPS_TAC exec [i] THEN
    (if i mod 2 = 0 then HT_WRAP_STACK_TAC else ALL_TAC)) (1--(2*n)));;

let ht_wrap_frame_tac n =
  let offsets = map (fun i ->
     WORD_RULE(vsubst [mk_small_numeral(8*i),`a:num`;mk_small_numeral(n-8*i),`b:num`;
                       mk_small_numeral n,`size:num`]
       `word_sub s (word a):int64 = word_add (word_sub s (word size)) (word b)`))
   (1--(n/8-1)) in
  HT_WRAP_STACK_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE offsets) THEN MONOTONE_MAYCHANGE_TAC;;

let HT_WRAPB = prove
 (ht_wrapb_spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_WRAPB_EXEC;C_ARGUMENTS;SOME_FLAGS;ht_type_fields;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ht_wrap_push_tac HT_WRAPB_EXEC 7 THEN
  X86_STEPS_TAC HT_WRAPB_EXEC [15;16] THEN HT_WRAP_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_wrapb_mc,HT_WRAPB_EXEC,72,ht_constructor_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;HT_STORAGE;ht_heads]
      HT_CONSTRUCTOR_DECLARATION)
   [`names:num->string->bool`;`types:num->type->bool`;`us:type list`;`ks:int64 list`;
    `bs:byte list`;`a:int64`;`classes:int64`;`base:int64`;`cap:num`;`tbl:int64`;
    `slots:int64`;`ws:int64 list`;`limit:num`;`pc + 72`;`word_sub stack (word 64):int64`;
    `word(pc+47):int64`] 17 THENL
   [ASM_REWRITE_TAC(map (ht_wrap_offset 8) (1--7));ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_wrap_offset 8 1]) THEN
  ASM_CASES_TAC `read RAX s17 = word 0` THENL
   [X86_STEPS_TAC HT_WRAPB_EXEC [18] THEN
    HT_PAIR_STACK_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE
     [WORD_RULE `word_add (word_sub s (word 56)) (word 56):int64 = s`]) THEN
    X86_STEPS_TAC HT_WRAPB_EXEC [19;20;21] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN ht_wrap_frame_tac 144;ALL_TAC] THEN
  UNDISCH_TAC `ht_constructor_post names types us (ks:int64 list) (bs:byte list) base cap tbl slots limit s17` THEN
  ASM_REWRITE_TAC[ht_constructor_post;ht_type_post;VAL_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:type`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `types':num->type->bool` (X_CHOOSE_THEN `ks':int64 list`
       (X_CHOOSE_THEN `ws':int64 list` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `LENGTH(ws':int64 list) = SUC(LENGTH(ws:int64 list)) /\
                 LENGTH ws' <= limit /\ LENGTH(ks':int64 list) <= cap` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(ws':int64 list) = SUC(LENGTH(us:type list)) /\
                  LENGTH(ws:int64 list) = LENGTH us` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ht_entries;LENGTH];ALL_TAC] THEN
    ASM_REWRITE_TAC[LE_SUC_LT] THEN ASM_MESON_TAC[ht_dictionary;ARITH_RULE `n < k ==> SUC n <= k`];ALL_TAC] THEN
  UNDISCH_TAC `ht_dictionary (ht_hash cap) cap base tbl (2 EXP 28) ks' s17` THEN
  REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_heads] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_arena]) THEN
  SUBGOAL_THEN `read RDX s17 = word(LENGTH(ks':int64 list))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_VAL];ALL_TAC] THEN
  UNDISCH_THEN `LENGTH(ks':int64 list) = val(read RDX s17)` (K ALL_TAC) THEN
  SUBGOAL_THEN `~(val(read RAX s17) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0];ALL_TAC] THEN
  X86_STEPS_TAC HT_WRAPB_EXEC [18] THEN
  RULE_ASSUM_TAC (REWRITE_RULE
   [WORD_RULE `word_add (word_sub s (word 56)) (word 56):int64 = s`]) THEN
  X86_STEPS_TAC HT_WRAPB_EXEC (19--25) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `ty:type` THEN REWRITE_TAC[ht_type_commit] THEN
    MAP_EVERY EXISTS_TAC [`types':num->type->bool`;`ks':int64 list`;`ws':int64 list`] THEN
    ASM_REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_heads;ht_arena;ht_type_fields;ADD1;GSYM WORD_ADD];
    ALL_TAC] THEN
  ht_wrap_frame_tac 144);;
