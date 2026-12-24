(* The c, e and f wrappers share a term publication interface. *)
needs "../outer-proof/wrapa.ml";;

let HT_WRAPC_EXEC = X86_MK_EXEC_RULE ht_wrapc_mc;;
let HT_WRAPE_EXEC = X86_MK_EXEC_RULE ht_wrape_mc;;
let HT_WRAPF_EXEC = X86_MK_EXEC_RULE ht_wrapf_mc;;

let ht_term_fields = new_definition
 `ht_term_fields ctx base cap heads mb slots nk nw s <=>
    read (memory :> bytes64 (word_add ctx (word 64))) s = base /\
    read (memory :> bytes64 (word_add ctx (word 72))) s = word nk /\
    read (memory :> bytes64 (word_add ctx (word 80))) s = word cap /\
    read (memory :> bytes64 (word_add ctx (word 88))) s = heads /\
    read (memory :> bytes64 (word_add ctx (word 120))) s = mb /\
    read (memory :> bytes64 (word_add ctx (word 128))) s = word nw /\
    read (memory :> bytes64 (word_add ctx (word 136))) s = word slots`;;

let ht_term_commit = new_definition
 `ht_term_commit names types nodes vs tm ctx base cap heads mb slots s <=>
    ?nodes' ts' ws'.
       LENGTH ws' <= slots /\
       ht_dictionary (ht_term_hash cap) cap base heads (2 EXP 28) ts' s /\
       ht_dag names types nodes' ts' /\ (!i x. nodes i x ==> nodes' i x) /\
       ht_arena mb ws' s /\ ht_entries (ht_reference types nodes') (CONS tm vs) ws' /\
       ht_term_fields ctx base cap heads mb slots (LENGTH ts') (LENGTH ws') s`;;

let ht_wrap_term_spec =
 `!names types nodes us vs ks ts bs a tbl tb tys tybase mb tms slots base cap heads ctx pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\
    ht_dag names types nodes ts /\
    ht_entries (ht_type_slot types) us tys /\ ht_entries (ht_reference types nodes) vs tms /\
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH ks < 2 EXP 31 /\ LENGTH tys <= 2 EXP 61 /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\ LENGTH tms <= slots /\ slots <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 216),216))
      [(word pc,LENGTH mc);(a,LENGTH bs);(tbl,512);(tb,8*LENGTH tys);
       (tybase,16*LENGTH ks);(ctx,152)] /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 28)) /\
    ALL (nonoverlapping (mb,8*slots)) [(base,16*cap);(heads,8*(2 EXP 28))] /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH mc);(word_sub stack (word 216),224)]
      [(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots);(ctx,152)] /\
    ALL (nonoverlapping (ctx,152)) [(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word pc /\ read RSP s = stack /\ read RBX s = ctx /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [a;word(LENGTH bs)] s /\
           read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
           read (memory :> bytes64 (word_add ctx (word 104))) s = word(LENGTH tys) /\
           read (memory :> bytes64 (word_add ctx (word 96))) s = tb /\
           read (memory :> bytes64 (word_add ctx (word 32))) s = tybase /\
           ht_term_fields ctx base cap heads mb slots (LENGTH ts) (LENGTH tms) s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena tb tys s /\
           ht_key_reads ks tybase s /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s /\
           ht_arena mb tms s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/
            ?tm. ht_read_tmline us vs (CONS octet (MAP val bs)) = SOME tm /\
                 ht_term_commit names types nodes vs tm ctx base cap heads mb slots s))
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 216),216);
                  memory :> bytes(base,16*cap);memory :> bytes(heads,8*(2 EXP 28));
                  memory :> bytes(mb,8*slots)] ,,
       MAYCHANGE [memory :> bytes64 (word_add ctx (word 72));
                  memory :> bytes64 (word_add ctx (word 128))])`;;

let ht_wrap_term_goal mc op =
  vsubst [lhs(concl mc),`mc:byte list`;mk_small_numeral op,`octet:num`] ht_wrap_term_spec;;

let ht_wrapc_spec = ht_wrap_term_goal ht_wrapc_mc 99;;
let ht_wrape_spec = ht_wrap_term_goal ht_wrape_mc 101;;
let ht_wrapf_spec = ht_wrap_term_goal ht_wrapf_mc 102;;

let ht_wrap_term_start exec =
  REWRITE_TAC[ALL;ALLPAIRS;fst exec;C_ARGUMENTS;SOME_FLAGS;ht_term_fields;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;HT_STORAGE;ht_key_reads;ht_heads] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0";;

let ht_wrap_term_rule =
  REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;HT_STORAGE;ht_key_reads;ht_heads];;

let ht_wrap_branch exec idx size scratch =
  let st = mk_var("s"^string_of_int idx,`:x86state`)
  and n = mk_small_numeral (size - 8) in
  let reset =
    X86_STEPS_TAC exec [idx+1] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE(vsubst [n,`n:num`]
     `word_add (word_sub s (word n)) (word n):int64 = s`)]) in
  RULE_ASSUM_TAC (REWRITE_RULE[ht_wrap_offset (size/8) 1]) THEN
  ASM_CASES_TAC (vsubst [st,`s:x86state`] `read RAX s = word 0`) THENL
   [reset THEN X86_STEPS_TAC exec ((idx+2)--(idx+4)) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN ht_wrap_frame_tac scratch;ALL_TAC];;

let ht_wrap_term_success exec idx size =
  let st = mk_var("s"^string_of_int idx,`:x86state`)
  and n = mk_small_numeral (size - 8) in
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
  UNDISCH_TAC (vsubst [st,`s:x86state`] `ht_dictionary (ht_term_hash cap) cap base heads (2 EXP 28) ts' s`) THEN
  REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_key_reads;ht_heads] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_arena]) THEN
  SUBGOAL_THEN (vsubst [st,`s:x86state`] `read RAX s = word(LENGTH(ts':int64 list))`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_VAL];ALL_TAC] THEN
  UNDISCH_THEN (vsubst [st,`s:x86state`] `LENGTH(ts':int64 list) = val(read RAX s)`) (K ALL_TAC) THEN
  SUBGOAL_THEN `~(word(LENGTH(ts':int64 list)):int64 = word 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word(LENGTH(ts':int64 list)):int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0];ALL_TAC] THEN
  X86_STEPS_TAC exec [idx+1] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE(vsubst [n,`n:num`]
   `word_add (word_sub s (word n)) (word n):int64 = s`)]) THEN
  X86_STEPS_TAC exec ((idx+2)--(idx+8)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `tm:term` THEN REWRITE_TAC[ht_term_commit] THEN
    MAP_EVERY EXISTS_TAC [`nodes':num->term->bool`;`ts':int64 list`;`ws':int64 list`] THEN
    ASM_REWRITE_TAC[ht_dictionary;HT_STORAGE;ht_key_reads;ht_heads;ht_arena;ht_term_fields;ADD1;GSYM WORD_ADD;WORD_VAL];
    ht_wrap_frame_tac 216];;

let HT_WRAPC = prove
 (ht_wrapc_spec,
  ht_wrap_term_start HT_WRAPC_EXEC THEN
  X86_STEPS_TAC HT_WRAPC_EXEC [1] THEN
  EVERY(map (fun i -> X86_STEPS_TAC HT_WRAPC_EXEC [i] THEN
    (if i mod 2 = 1 then HT_WRAP_STACK_TAC else ALL_TAC)) (2--17)) THEN
  X86_STEPS_TAC HT_WRAPC_EXEC (18--21) THEN HT_WRAP_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_wrapc_mc,HT_WRAPC_EXEC,101,ht_constant_mc,ht_wrap_term_rule HT_CONSTANT_DECLARATION)
   [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `us:type list`;`vs:term list`;`ks:int64 list`;`ts:int64 list`;`bs:byte list`;`a:int64`;
    `tbl:int64`;`tb:int64`;`tys:int64 list`;`tybase:int64`;`mb:int64`;`tms:int64 list`;
    `slots:num`;`base:int64`;`cap:num`;`heads:int64`;`pc + 101`;
    `word_sub stack (word 80):int64`;`word(pc+70):int64`] 22 THENL
   [ASM_REWRITE_TAC(map (ht_wrap_offset 10) (1--8));ALL_TAC] THEN
  ht_wrap_branch HT_WRAPC_EXEC 22 80 216 THEN
  ht_wrap_term_success HT_WRAPC_EXEC 22 80);;

(* The wrapper has already checked capacity. Forward the term references
   without duplicating them in a second stack frame. *)
let ht_near_outputs =
  [ht_decl_post;ht_dictionary;HT_STORAGE;ht_heads];;

let ht_near_wrap_tac mc exec submc subth op =
  ht_wrap_term_start exec THEN
  SUBGOAL_THEN `val(word(LENGTH(tms:int64 list)):int64) = LENGTH tms /\
                val(word slots:int64) = slots /\ LENGTH tms <= 2 EXP 61`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN REPEAT CONJ_TAC THEN
    TRY (MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(tms:int64 list) < slots` THENL
   [ALL_TAC; X86_STEPS_TAC exec (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN ht_wrap_frame_tac 216] THEN
  X86_STEPS_TAC exec [1;2;3] THEN
  EVERY(map (fun i -> X86_STEPS_TAC exec [i] THEN
    (if i mod 2 = 1 then HT_WRAP_STACK_TAC else ALL_TAC)) (4--15)) THEN
  X86_STEPS_TAC exec (16--19) THEN HT_WRAP_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (mc,exec,162,submc,REWRITE_RULE (ht_comb_changes::ht_near_outputs) (ht_wrap_term_rule subth))
   [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `ks:int64 list`;`us:type list`;`vs:term list`;`bs:byte list`;`a:int64`;`tbl:int64`;
    `tys:int64 list`;`tb:int64`;`tms:int64 list`;`mb:int64`;`tybase:int64`;`base:int64`;
    `ts:int64 list`;`cap:num`;`heads:int64`;`pc + 162`;`word_sub stack (word 56):int64`;
    `word(pc+66):int64`] 20 THENL
   [ASM_REWRITE_TAC(map (ht_wrap_offset 7) (1--6));ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_wrap_offset 7 1]) THEN
  X86_STEPS_TAC exec (21--25) THEN HT_WRAP_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (mc,exec,127,ht_emit_mc,REWRITE_RULE (ht_arena::ht_near_outputs) HT_EMIT_DECL)
   [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `vs:term list`;`ts:int64 list`;
    vsubst [mk_small_numeral op,`octet:num`]
      `ht_read_tmline us vs (CONS octet (MAP val (bs:byte list)))`;
    `mb:int64`;`tms:int64 list`;`slots:num`;`cap:num`;`base:int64`;`heads:int64`;
    `pc + 127`;`word_sub stack (word 56):int64`;`word(pc+93):int64`] 26 THEN
  ht_wrap_branch exec 26 56 216 THEN
  ht_wrap_term_success exec 26 56;;

let HT_WRAPE = prove
 (ht_wrape_spec,ht_near_wrap_tac ht_wrape_mc HT_WRAPE_EXEC ht_combine_mc HT_COMB_DECLARATION 101);;

let HT_WRAPF = prove
 (ht_wrapf_spec,ht_near_wrap_tac ht_wrapf_mc HT_WRAPF_EXEC ht_abs_mc HT_ABS_DECLARATION 102);;
