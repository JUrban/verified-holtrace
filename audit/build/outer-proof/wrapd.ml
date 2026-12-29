(* The d wrapper updates the name count alongside the term counts. *)
needs "../outer-proof/wrapterm.ml";;

let HT_WRAPD_EXEC = X86_MK_EXEC_RULE ht_wrapd_mc;;

let ht_wrapd_spec =
 `!names types nodes us vs ns ks ts bs a tbl tb tys nb nc nh mb tms slots base cap heads ctx pc stack ra.
    ht_graph ht_namekey names ns /\ ht_graph (ht_tykey names) types ks /\
    ht_dag names types nodes ts /\
    ht_entries (ht_type_slot types) us tys /\ ht_entries (ht_reference types nodes) vs tms /\
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH ks < 2 EXP 31 /\ LENGTH tys <= 2 EXP 61 /\
    LENGTH ns <= nc /\ nc < 2 EXP 31 /\ LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    LENGTH tms <= slots /\ slots <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 144),144))
      [(word pc,LENGTH ht_wrapd_mc);(a,LENGTH bs);(tbl,512);(tb,8*LENGTH tys);(ctx,152)] /\
    nonoverlapping (nb,16*nc) (nh,8*(2 EXP 28)) /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 28)) /\
    ALL (nonoverlapping (mb,8*slots)) [(base,16*cap);(heads,8*(2 EXP 28))] /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_wrapd_mc);(word_sub stack (word 144),152)]
      [(nb,16*nc);(nh,8*(2 EXP 28));(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots);(ctx,152)] /\
    ALLPAIRS nonoverlapping [(nb,16*nc);(nh,8*(2 EXP 28))]
      [(a,LENGTH bs);(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)] /\
    ALL (nonoverlapping (ctx,152))
      [(nb,16*nc);(nh,8*(2 EXP 28));(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_wrapd_mc /\
           read RIP s = word pc /\ read RSP s = stack /\ read RBX s = ctx /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs)] s /\
           read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
           read (memory :> bytes64 (word_add ctx (word 104))) s = word(LENGTH tys) /\
           read (memory :> bytes64 (word_add ctx (word 96))) s = tb /\
           ht_name_fields ctx nb nc nh (LENGTH ns) s /\
           ht_term_fields ctx base cap heads mb slots (LENGTH ts) (LENGTH tms) s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena tb tys s /\
           ht_storage (ht_hash nc) ns nb s /\ ht_heads (ht_hash nc) ns nh (2 EXP 28) s /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s /\
           ht_arena mb tms s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/
            ?tm names'. ht_read_tmline us vs (CONS 100 (MAP val bs)) = SOME tm /\
                 ht_name_commit names names' ctx nb nc nh s /\
                 ht_term_commit names' types nodes vs tm ctx base cap heads mb slots s))
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 144),144);
                  memory :> bytes(nb,16*nc);memory :> bytes(nh,8*(2 EXP 28));
                  memory :> bytes(base,16*cap);memory :> bytes(heads,8*(2 EXP 28));
                  memory :> bytes(mb,8*slots)] ,,
       MAYCHANGE [memory :> bytes64 (word_add ctx (word 8));
                  memory :> bytes64 (word_add ctx (word 72));
                  memory :> bytes64 (word_add ctx (word 128))])`;;

let ht_run_wrapd spec code exec variable declaration extra result post rewrites =
  prove (spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst exec;C_ARGUMENTS;SOME_FLAGS;ht_term_fields;
              ht_name_fields;ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ht_wrap_push_tac exec 11 THEN
  X86_STEPS_TAC exec (23--26) THEN HT_WRAP_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (code,exec,115,variable,ht_wrap_term_rule declaration)
   (extra @ [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `us:type list`;`vs:term list`;`ns:int64 list`;`ks:int64 list`;`ts:int64 list`;
    `bs:byte list`;`a:int64`;`tbl:int64`;`tb:int64`;`tys:int64 list`;
    `nb:int64`;`nc:num`;`nh:int64`;`mb:int64`;`tms:int64 list`;`slots:num`;
    `base:int64`;`cap:num`;`heads:int64`;`pc + 115`;
    `word_sub stack (word 96):int64`;`word(pc+80):int64`]) 27 THENL
   [ASM_REWRITE_TAC(map (ht_wrap_offset 12) (1--11));ALL_TAC] THEN
  ht_wrap_branch exec 27 96 144 THEN
  UNDISCH_TAC result THEN
  ASM_REWRITE_TAC[post] THEN
  DISCH_THEN(X_CHOOSE_THEN `names':num->string->bool`
    (X_CHOOSE_THEN `ns':int64 list` (X_CHOOSE_THEN `text:string`
      (X_CHOOSE_THEN `ty:type` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `LENGTH(ns':int64 list) <= nc` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_dictionary];ALL_TAC] THEN
  UNDISCH_TAC `ht_dictionary (ht_hash nc) nc nb nh (2 EXP 28) ns' s27` THEN
  REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_heads] THEN STRIP_TAC THEN
  SUBGOAL_THEN `read R11 s27 = word(LENGTH(ns':int64 list))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_VAL];ALL_TAC] THEN
  UNDISCH_THEN `LENGTH(ns':int64 list) = val(read R11 s27)` (K ALL_TAC) THEN
  FIRST_X_ASSUM (MP_TAC o check
    (fun th -> fst(dest_const(fst(strip_comb(concl th)))) = "ht_emit_post")) THEN
  ASM_REWRITE_TAC[ht_emit_post;VAL_EQ_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `tm:term` (X_CHOOSE_THEN `ws':int64 list`
    (X_CHOOSE_THEN `ts':int64 list` (X_CHOOSE_THEN `nodes':num->term->bool`
       STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `LENGTH(ws':int64 list) = SUC(LENGTH(tms:int64 list)) /\
                 LENGTH ws' <= slots /\ LENGTH(ts':int64 list) <= cap` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(ws':int64 list) = SUC(LENGTH(vs:term list)) /\
                  LENGTH(tms:int64 list) = LENGTH vs` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ht_entries;LENGTH];ALL_TAC] THEN
    ASM_REWRITE_TAC[LE_SUC_LT] THEN ASM_MESON_TAC[ht_dictionary;ARITH_RULE `n < k ==> SUC n <= k`];ALL_TAC] THEN
  UNDISCH_TAC `ht_dictionary (ht_term_hash cap) cap base heads (2 EXP 28) ts' s27` THEN
  REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_heads] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_arena]) THEN
  SUBGOAL_THEN `read RAX s27 = word(LENGTH(ts':int64 list))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_VAL];ALL_TAC] THEN
  UNDISCH_THEN `LENGTH(ts':int64 list) = val(read RAX s27)` (K ALL_TAC) THEN
  SUBGOAL_THEN `~(word(LENGTH(ts':int64 list)):int64 = word 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word(LENGTH(ts':int64 list)):int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0];ALL_TAC] THEN
  X86_STEPS_TAC exec [28] THEN
  RULE_ASSUM_TAC (REWRITE_RULE
   [WORD_RULE `word_add (word_sub s (word 88)) (word 88):int64 = s`]) THEN
  X86_STEPS_TAC exec (29--36) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`tm:term`;`names':num->string->bool`] THEN
    ASM_REWRITE_TAC(ht_name_commit::ht_term_commit::rewrites) THEN CONJ_TAC THENL
     [EXISTS_TAC `ns':int64 list` THEN
      ASM_REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_heads;ht_name_fields];
      MAP_EVERY EXISTS_TAC [`nodes':num->term->bool`;`ts':int64 list`;`ws':int64 list`] THEN
      ASM_REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_heads;ht_arena;ht_term_fields;ADD1;GSYM WORD_ADD]];
    ht_wrap_frame_tac 144]);;

let HT_WRAPD = ht_run_wrapd ht_wrapd_spec ht_wrapd_mc HT_WRAPD_EXEC
  ht_variable_mc HT_VARIABLE_DECLARATION []
  `ht_variable_post names types nodes us vs ns ts bs nb nc nh mb slots cap base heads s27`
  ht_variable_post [];;
