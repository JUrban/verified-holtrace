(* The a wrapper commits the new name count as well as both type counts. *)
needs "../outer-proof/wrapb.ml";;

let HT_WRAPA_EXEC = X86_MK_EXEC_RULE ht_wrapa_mc;;

let ht_name_fields = new_definition
 `ht_name_fields ctx nb nc nh nn s <=>
    read (memory :> bytes64 ctx) s = nb /\
    read (memory :> bytes64 (word_add ctx (word 8))) s = word nn /\
    read (memory :> bytes64 (word_add ctx (word 16))) s = word nc /\
    read (memory :> bytes64 (word_add ctx (word 24))) s = nh`;;

let ht_name_commit = new_definition
 `ht_name_commit names names' ctx nb nc nh s <=>
    ?ns'. ht_dictionary (ht_hash nc) nc nb nh (2 EXP 28) ns' s /\
          ht_graph ht_namekey names' ns' /\ (!i x. names i x ==> names' i x) /\
          ht_name_fields ctx nb nc nh (LENGTH ns') s`;;

let ht_wrapa_spec =
 `!names types us ns ks bs a nb nc nh base cap tbl slots ws limit ctx pc stack ra.
    ht_graph ht_namekey names ns /\ ht_graph (ht_tykey names) types ks /\
    ht_entries (ht_type_slot types) us ws /\ LENGTH bs < 2 EXP 64 /\
    LENGTH ns <= nc /\ nc < 2 EXP 31 /\
    LENGTH ks <= cap /\ cap < 2 EXP 31 /\ LENGTH ws <= limit /\ limit <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 104),104))
      [(word pc,LENGTH ht_wrapa_mc);(a,LENGTH bs);(ctx,152)] /\
    nonoverlapping (nb,16*nc) (nh,8*(2 EXP 28)) /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALL (nonoverlapping (slots,8*limit)) [(base,16*cap);(tbl,8*(2 EXP 28))] /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_wrapa_mc);(word_sub stack (word 104),112)]
      [(nb,16*nc);(nh,8*(2 EXP 28));(base,16*cap);(tbl,8*(2 EXP 28));(slots,8*limit);(ctx,152)] /\
    ALLPAIRS nonoverlapping [(nb,16*nc);(nh,8*(2 EXP 28))]
      [(base,16*cap);(tbl,8*(2 EXP 28));(slots,8*limit);(a,LENGTH bs)] /\
    ALL (nonoverlapping (ctx,152))
      [(nb,16*nc);(nh,8*(2 EXP 28));(base,16*cap);(tbl,8*(2 EXP 28));(slots,8*limit)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_wrapa_mc /\
           read RIP s = word pc /\ read RSP s = stack /\ read RBX s = ctx /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs)] s /\
           ht_name_fields ctx nb nc nh (LENGTH ns) s /\
           ht_type_fields ctx base cap tbl slots limit (LENGTH ks) (LENGTH ws) s /\
           ht_input s a bs /\
           ht_storage (ht_hash nc) ns nb s /\ ht_heads (ht_hash nc) ns nh (2 EXP 28) s /\
           ht_storage (ht_hash cap) ks base s /\ ht_heads (ht_hash cap) ks tbl (2 EXP 28) s /\
           ht_arena slots ws s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/
            ?ty names'. ht_read_tyline us (CONS 97 (MAP val bs)) = SOME ty /\
                 ht_name_commit names names' ctx nb nc nh s /\
                 ht_type_commit names' types us ty ctx base cap tbl slots limit s))
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 104),104);
                  memory :> bytes(nb,16*nc);memory :> bytes(nh,8*(2 EXP 28));
                  memory :> bytes(base,16*cap);memory :> bytes(tbl,8*(2 EXP 28));
                  memory :> bytes(slots,8*limit)] ,,
       MAYCHANGE [memory :> bytes64 (word_add ctx (word 8));
                  memory :> bytes64 (word_add ctx (word 40));
                  memory :> bytes64 (word_add ctx (word 104))])`;;

let HT_WRAPA = prove
 (ht_wrapa_spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_WRAPA_EXEC;C_ARGUMENTS;SOME_FLAGS;ht_type_fields;
              ht_name_fields;ht_input;ht_arena;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ht_wrap_push_tac HT_WRAPA_EXEC 7 THEN
  X86_STEPS_TAC HT_WRAPA_EXEC (15--19) THEN HT_WRAP_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_wrapa_mc,HT_WRAPA_EXEC,84,ht_tyvar_mc,
    REWRITE_RULE[ht_input;ht_arena;HT_STORAGE;ht_heads] HT_TYVAR_DECLARATION)
   [`names:num->string->bool`;`types:num->type->bool`;`us:type list`;`ns:int64 list`;`ks:int64 list`;
    `bs:byte list`;`a:int64`;`nb:int64`;`nc:num`;`nh:int64`;`base:int64`;`cap:num`;`tbl:int64`;
    `slots:int64`;`ws:int64 list`;`limit:num`;`pc + 84`;`word_sub stack (word 64):int64`;
    `word(pc+55):int64`] 20 THENL
   [ASM_REWRITE_TAC(map (ht_wrap_offset 8) (1--7));ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_wrap_offset 8 1]) THEN
  ASM_CASES_TAC `read RAX s20 = word 0` THENL
   [X86_STEPS_TAC HT_WRAPA_EXEC [21] THEN
    HT_PAIR_STACK_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE
     [WORD_RULE `word_add (word_sub s (word 56)) (word 56):int64 = s`]) THEN
    X86_STEPS_TAC HT_WRAPA_EXEC [22;23;24] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN ht_wrap_frame_tac 104;ALL_TAC] THEN
  UNDISCH_TAC `ht_tyvar_post names types us (ns:int64 list) (ks:int64 list) (bs:byte list)
                               nb nc nh base cap tbl slots limit s20` THEN
  ASM_REWRITE_TAC[ht_tyvar_post;ht_type_post;VAL_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `names':num->string->bool`
    (X_CHOOSE_THEN `ns':int64 list` (X_CHOOSE_THEN `ty:type`
      (REPEAT_TCL CONJUNCTS_THEN
       (fun th -> if is_exists (concl th) then
         X_CHOOSE_THEN `types':num->type->bool` (X_CHOOSE_THEN `ks':int64 list`
           (X_CHOOSE_THEN `ws':int64 list` STRIP_ASSUME_TAC)) th
        else ASSUME_TAC th))))) THEN
  SUBGOAL_THEN `LENGTH(ns':int64 list) <= nc` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_dictionary];ALL_TAC] THEN
  UNDISCH_TAC `ht_dictionary (ht_hash nc) nc nb nh (2 EXP 28) ns' s20` THEN
  REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_heads] THEN STRIP_TAC THEN
  SUBGOAL_THEN `read R11 s20 = word(LENGTH(ns':int64 list))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_VAL];ALL_TAC] THEN
  UNDISCH_THEN `LENGTH(ns':int64 list) = val(read R11 s20)` (K ALL_TAC) THEN
  SUBGOAL_THEN `LENGTH(ws':int64 list) = SUC(LENGTH(ws:int64 list)) /\
                 LENGTH ws' <= limit /\ LENGTH(ks':int64 list) <= cap` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(ws':int64 list) = SUC(LENGTH(us:type list)) /\
                  LENGTH(ws:int64 list) = LENGTH us` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ht_entries;LENGTH];ALL_TAC] THEN
    ASM_REWRITE_TAC[LE_SUC_LT] THEN ASM_MESON_TAC[ht_dictionary;ARITH_RULE `n < k ==> SUC n <= k`];ALL_TAC] THEN
  UNDISCH_TAC `ht_dictionary (ht_hash cap) cap base tbl (2 EXP 28) ks' s20` THEN
  REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_heads] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_arena]) THEN
  SUBGOAL_THEN `read RDX s20 = word(LENGTH(ks':int64 list))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_VAL];ALL_TAC] THEN
  UNDISCH_THEN `LENGTH(ks':int64 list) = val(read RDX s20)` (K ALL_TAC) THEN
  SUBGOAL_THEN `~(val(read RAX s20) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0];ALL_TAC] THEN
  X86_STEPS_TAC HT_WRAPA_EXEC [21] THEN
  RULE_ASSUM_TAC (REWRITE_RULE
   [WORD_RULE `word_add (word_sub s (word 56)) (word 56):int64 = s`]) THEN
  X86_STEPS_TAC HT_WRAPA_EXEC (22--29) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`ty:type`;`names':num->string->bool`] THEN
    ASM_REWRITE_TAC[ht_name_commit;ht_type_commit] THEN CONJ_TAC THENL
     [EXISTS_TAC `ns':int64 list` THEN
      ASM_REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_heads;ht_name_fields];
      MAP_EVERY EXISTS_TAC [`types':num->type->bool`;`ks':int64 list`;`ws':int64 list`] THEN
      ASM_REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_heads;ht_arena;ht_type_fields;ADD1;GSYM WORD_ADD]];
    ht_wrap_frame_tac 104]);;
