(* Read and publish the two primitive constants of the pure checker. *)
needs "../../proof/typed_fetch.ml";;
needs "../../proof/atom.ml";;
needs "../../proof/primitive.ml";;

let ht_constant_mc = define_assert_from_elf "ht_constant_mc" "../constant.o"
 ([0x4c;0x8d;0x0c;0x37;0x41;0x51;0xe8;0xf5;0x00;0x00;0x00;0x5f;
   0x48;0x83;0xfa;0x01;0x0f;0x85;0xe7;0x00;0x00;0x00;0x48;0x0f;
   0xb6;0x57;0xff;0x48;0x83;0xfa;0x3d;0x74;0x11;0x48;0x83;0xfa;
   0x40;0x0f;0x85;0xd2;0x00;0x00;0x00;0xba;0x01;0x00;0x00;0x00;
   0xeb;0x02;0x31;0xd2;0x48;0x89;0xc6;0x48;0x8b;0x7c;0x24;0x40;
   0x50;0xe8;0xfd;0x01;0x00;0x00;0x41;0x59;0x48;0x85;0xc0;0x0f;
   0x84;0xb0;0x00;0x00;0x00;0x48;0x89;0xc1;0x48;0x8b;0x7c;0x24;
   0x20;0x48;0x8b;0x74;0x24;0x28;0x48;0x8b;0x54;0x24;0x30;0x4c;
   0x8b;0x44;0x24;0x38]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_atom_mc)))
  @ [0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_fetch_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_primitive_mc))));;

let HT_CONSTANT_EXEC = X86_MK_EXEC_RULE ht_constant_mc;;

let HT_CONSTANT_LENGTH = prove
 (`!vs ty zs. ~(LENGTH(zs:byte list) = 1) ==>
       ht_typed_node vs 99 ty (MAP val zs) = NONE`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x. ~(MAP val (zs:byte list) = [x])` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `LENGTH:num list->num`) THEN
    REWRITE_TAC[LENGTH_MAP;LENGTH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_typed_node;ht_candidate;ht_read_const;ht_bind]);;

let HT_SINGLE_INPUT = prove
 (`!s a ds b. ht_input s a (APPEND ds [b]) ==>
     read (memory :> bytes8 (word_add a (word(LENGTH ds)))) s = b`,
  REWRITE_TAC[HT_INPUT_APPEND;HT_INPUT_CONS] THEN MESON_TAC[]);;

let HT_SINGLE_BYTE = prove
 (`!zs:byte list. LENGTH zs = 1 ==> ?b. zs = [b]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH;ARITH_EQ;
     ARITH_RULE `SUC n = 1 <=> n = 0`;LENGTH_EQ_NIL] THEN MESON_TAC[]);;

let ht_constant_spec =
 `!names types nodes us vs ks ts bs a tbl tb tys tybase mb tms slots base cap heads pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\
    ht_dag names types nodes ts /\
    ht_entries (ht_type_slot types) us tys /\ ht_entries (ht_reference types nodes) vs tms /\
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH ks < 2 EXP 31 /\ LENGTH tys <= 2 EXP 61 /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\ LENGTH tms <= slots /\ slots <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 32),32))
      [(word pc,LENGTH ht_constant_mc);(a,LENGTH bs);(tbl,512);(tb,8*LENGTH tys);
       (tybase,16*LENGTH ks)] /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 28)) /\
    ALL (nonoverlapping (mb,8*slots)) [(base,16*cap);(heads,8*(2 EXP 28))] /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_constant_mc);(word_sub stack (word 32),104)]
      [(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_constant_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = mb /\
           read (memory :> bytes64 (word_add stack (word 16))) s = word(LENGTH tms) /\
           read (memory :> bytes64 (word_add stack (word 24))) s = word slots /\
           read (memory :> bytes64 (word_add stack (word 32))) s = base /\
           read (memory :> bytes64 (word_add stack (word 40))) s = word(LENGTH ts) /\
           read (memory :> bytes64 (word_add stack (word 48))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 56))) s = heads /\
           read (memory :> bytes64 (word_add stack (word 64))) s = tybase /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);tb] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena tb tys s /\
           ht_key_reads ks tybase s /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s /\
           ht_arena mb tms s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_emit_post names types nodes vs ts (ht_read_tmline us vs (CONS 99 (MAP val bs)))
                mb slots cap base heads s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap);memory :> bytes(heads,8*(2 EXP 28));
                  memory :> bytes(mb,8*slots)])`;;
let HT_CONSTANT_DECLARATION = prove
 (ht_constant_spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst HT_CONSTANT_EXEC;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;HT_STORAGE;ht_key_reads;ht_heads] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_CONSTANT_EXEC [1;2;3] THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_constant_mc,HT_CONSTANT_EXEC,256,ht_fetch_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] HT_FETCH_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`tys:int64 list`;`tb:int64`;
    `pc + 256`;`word_sub stack (word 16):int64`;`word(pc+11):int64`] 4 THEN
  HT_PAIR_STACK_TAC THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`us:type list`;
                `ks:int64 list`;`tys:int64 list`;`bs:byte list`;`s4:x86state`] HT_TYPED_FETCH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (X_CHOOSE_THEN `typeid:num` (X_CHOOSE_THEN `ty:type` (X_CHOOSE_THEN `ds:byte list`
     (X_CHOOSE_THEN `zs:byte list` STRIP_ASSUME_TAC))))) THENL
   [X86_STEPS_TAC HT_CONSTANT_EXEC [5] THEN HT_PAIR_STACK_TAC THEN
    X86_STEPS_TAC HT_CONSTANT_EXEC (6--9) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ht_emit_post;VAL_WORD_0];ALL_TAC] THEN
  REWRITE_TAC[GSYM (ASSUME `bs = APPEND (ds:byte list) zs`)] THEN
  REWRITE_TAC[ASSUME `!vs tag. ht_read_tmline us vs (CONS tag (MAP val (bs:byte list))) =
                           ht_typed_node vs tag ty (MAP val (zs:byte list))`] THEN
  X86_STEPS_TAC HT_CONSTANT_EXEC [5] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC HT_CONSTANT_EXEC [6] THEN
  SUBGOAL_THEN
   `val(word_sub (word(LENGTH(zs:byte list))) (word 1):int64) = 0 <=> LENGTH zs = 1`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_TYPED_SPACE) THEN
    ASM_SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD;DIMINDEX_64;MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(zs:byte list) = 1` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ALL_TAC;X86_STEPS_TAC HT_CONSTANT_EXEC (7--9) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[ht_emit_post;VAL_WORD_0;HT_CONSTANT_LENGTH]] THEN
  FIRST_ASSUM (X_CHOOSE_THEN `c:byte` SUBST_ALL_TAC o MATCH_MP HT_SINGLE_BYTE) THEN
  SUBGOAL_THEN `read (memory :> bytes8 (word_add a (word(LENGTH(ds:byte list))))) s6 = c`
    ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SINGLE_INPUT THEN
    UNDISCH_TAC `read (memory :> bytelist(a,LENGTH (bs:byte list))) s6 = bs` THEN
    ASM_REWRITE_TAC[ht_input];ALL_TAC] THEN
  X86_STEPS_TAC HT_CONSTANT_EXEC [7] THEN
  X86_VSTEPS_TAC HT_CONSTANT_EXEC [8] THEN
  SUBGOAL_THEN `read RDX s8 = word_zx (c:byte)` ASSUME_TAC THENL
   [SUBGOAL_THEN `word(LENGTH(APPEND (ds:byte list) [c]) + 18446744073709551615):int64 =
                   word(LENGTH ds)` (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[LENGTH_APPEND;LENGTH;ARITH_RULE `SUC 0 = 1`;WORD_ADD;GSYM WORD_ADD_ASSOC] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0];ALL_TAC] THEN
  DISCARD_OLDSTATE_TAC "s8" THEN
  X86_STEPS_TAC HT_CONSTANT_EXEC [9] THEN
  SUBGOAL_THEN `val(word_sub (word_zx (c:byte)) (word 61):int64) = 0 <=> val c = 61`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_64;ARITH;
             WORD_REDUCE_CONV `val(word 61:int64)`];ALL_TAC] THEN
  ASM_CASES_TAC `val(c:byte) = 61` THEN
  FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [X86_STEPS_TAC HT_CONSTANT_EXEC [10;14];
    X86_STEPS_TAC HT_CONSTANT_EXEC [10;11] THEN
    SUBGOAL_THEN `val(word_sub (word_zx (c:byte)) (word 64):int64) = 0 <=> val c = 64`
      (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
     [SIMP_TAC[VAL_WORD_SUB_EQ_0;VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_64;ARITH;
               WORD_REDUCE_CONV `val(word 64:int64)`];ALL_TAC] THEN
    ASM_CASES_TAC `val(c:byte) = 64` THEN
    FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
     [X86_STEPS_TAC HT_CONSTANT_EXEC [12;13;14];
      X86_STEPS_TAC HT_CONSTANT_EXEC [12;13;14] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[ht_emit_post;VAL_WORD_0;ht_typed_node;ht_candidate;ARITH_EQ;
                      ht_read_const;MAP;CONS_11;ht_bind]]] THEN
  X86_STEPS_TAC HT_CONSTANT_EXEC (15--18) THEN HT_PAIR_STACK_TAC THEN
  (SUBGOAL_THEN `read RDX s18 = word(if val(c:byte) = 64 then 1 else 0)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ];ALL_TAC]) THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_constant_mc,HT_CONSTANT_EXEC,575,ht_primitive_mc,REWRITE_RULE[HT_STORAGE;ht_key_reads] HT_PRIMITIVE)
   [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `ks:int64 list`;`vs:term list`;`typeid:num`;`ty:type`;`val(c:byte) = 64`;
    `tybase:int64`;`pc + 575`;`word_sub stack (word 16):int64`;`word(pc+66):int64`] 19 THEN
  REWRITE_TAC[ARITH_EQ] THEN HT_ARGS_STACK_TAC THEN
  (FIRST_X_ASSUM (fun th ->
    if is_const(fst(strip_comb (concl th))) && fst(dest_const(fst(strip_comb (concl th)))) = "ht_primitive_result"
    then MP_TAC th else failwith "primitive") THEN
   REWRITE_TAC[ht_primitive_result;ARITH_EQ] THEN DISCH_THEN(DISJ_CASES_THEN2
    STRIP_ASSUME_TAC (X_CHOOSE_THEN `tm:term` STRIP_ASSUME_TAC)) THENL
    [X86_STEPS_TAC HT_CONSTANT_EXEC [20] THEN HT_PAIR_STACK_TAC THEN
     X86_STEPS_TAC HT_CONSTANT_EXEC (21--24) THEN ENSURES_FINAL_STATE_TAC THEN
     ASM_REWRITE_TAC[ht_emit_post;VAL_WORD_0;MAP];ALL_TAC] THEN
   ABBREV_TAC `key:int64 = read RAX s19` THEN
   SUBGOAL_THEN `read RAX s19 = key` ASSUME_TAC THENL
    [EXPAND_TAC "key" THEN REFL_TAC;ALL_TAC] THEN
   UNDISCH_TAC `read RAX s19 = (key:int64)` THEN DISCH_THEN(K ALL_TAC) THEN
   X86_STEPS_TAC HT_CONSTANT_EXEC [20] THEN HT_PAIR_STACK_TAC THEN
   X86_STEPS_TAC HT_CONSTANT_EXEC [21] THEN
   RULE_ASSUM_TAC (REWRITE_RULE[VAL_EQ_0;ASSUME `~(key:int64 = word 0)`]) THEN
   X86_STEPS_TAC HT_CONSTANT_EXEC (22--27) THEN
   X86_SUBROUTINE_SIM_TAC
    (ht_constant_mc,HT_CONSTANT_EXEC,100,ht_atom_mc,REWRITE_RULE[ht_arena;HT_STORAGE;ht_key_reads;ht_heads] HT_ATOM_TERM)
    [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
     `vs:term list`;`ts:int64 list`;`tm:term`;`key:int64`;`typeid:num`;
     `base:int64`;`cap:num`;`heads:int64`;`mb:int64`;`tms:int64 list`;`slots:num`;
     `pc + 100`;`stack:int64`;`ra:int64`] 28 THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MAP]));;
