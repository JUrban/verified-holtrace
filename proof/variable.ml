(* Type reference followed by a variable name, through publication. *)
needs "../../proof/typed_fetch.ml";;
needs "../../proof/atom.ml";;
needs "../../proof/name.ml";;

let ht_variable_mc = define_assert_from_elf "ht_variable_mc" "../variable.o"
 ([0x4c;0x8d;0x0c;0x37;0x41;0x51;0xe8;0xf1;0x00;0x00;0x00;0x5f;
   0x48;0x83;0xfa;0xff;0x0f;0x84;0xe3;0x00;0x00;0x00;0x48;0x29;
   0xd7;0x48;0x89;0xd6;0x48;0x8b;0x54;0x24;0x40;0x48;0x8b;0x4c;
   0x24;0x48;0x4c;0x8b;0x44;0x24;0x50;0x4c;0x8b;0x4c;0x24;0x58;
   0x50;0xe8;0x05;0x02;0x00;0x00;0x41;0x59;0x48;0x85;0xc0;0x0f;
   0x84;0xb8;0x00;0x00;0x00;0x49;0x89;0xd3;0x48;0xc1;0xe0;0x1f;
   0x4a;0x8d;0x0c;0x08;0x48;0x8b;0x7c;0x24;0x20;0x48;0x8b;0x74;
   0x24;0x28;0x48;0x8b;0x54;0x24;0x30;0x4c;0x8b;0x44;0x24;0x38]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_atom_mc)))
  @ [0x31;0xc0;0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_fetch_mc)))
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_name_mc))));;

let HT_VARIABLE_EXEC = X86_MK_EXEC_RULE ht_variable_mc;;

let HT_TYPED_VARIABLE = prove
 (`!vs ty xs. ht_typed_node vs 100 ty xs =
         ht_bind (ht_symbol xs) (\text. SOME(Var text ty))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_typed_node;ht_candidate;ARITH_EQ] THEN
  MP_TAC(ISPEC `ht_symbol xs` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_bind;ht_wt;typeof]);;

let ht_variable_post = new_definition
 `ht_variable_post names types nodes us vs (ns:int64 list) (ts:int64 list) (bs:byte list) nb nc nh mb slots cap base heads s <=>
   (read RAX s = word 0 /\
     (ht_read_tmline us vs (CONS 100 (MAP val bs)) = NONE \/ nc < LENGTH ns + LENGTH bs)) \/
   (?names' ns' text ty.
       ht_read_tmline us vs (CONS 100 (MAP val bs)) = SOME(Var text ty) /\
       ht_dictionary (ht_hash nc) nc nb nh (2 EXP 28) ns' s /\
       ht_graph ht_namekey names' ns' /\ (!i x. names i x ==> names' i x) /\
       LENGTH ns' = val(read R11 s) /\
       ht_emit_post names' types nodes vs ts (SOME(Var text ty)) mb slots cap base heads s)`;;

let ht_variable_spec =
 `!names types nodes us vs ns ks ts bs a tbl tb tys nb nc nh mb tms slots base cap heads pc stack ra.
    ht_graph ht_namekey names ns /\ ht_graph (ht_tykey names) types ks /\
    ht_dag names types nodes ts /\
    ht_entries (ht_type_slot types) us tys /\ ht_entries (ht_reference types nodes) vs tms /\
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH ks < 2 EXP 31 /\ LENGTH tys <= 2 EXP 61 /\
    LENGTH ns <= nc /\ nc < 2 EXP 31 /\ LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    LENGTH tms <= slots /\ slots <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 48),48))
      [(word pc,LENGTH ht_variable_mc);(a,LENGTH bs);(tbl,512);(tb,8*LENGTH tys)] /\
    nonoverlapping (nb,16*nc) (nh,8*(2 EXP 28)) /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 28)) /\
    ALL (nonoverlapping (mb,8*slots)) [(base,16*cap);(heads,8*(2 EXP 28))] /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_variable_mc);(word_sub stack (word 48),144)]
      [(nb,16*nc);(nh,8*(2 EXP 28));(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)] /\
    ALLPAIRS nonoverlapping [(nb,16*nc);(nh,8*(2 EXP 28))]
      [(a,LENGTH bs);(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_variable_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = mb /\
           read (memory :> bytes64 (word_add stack (word 16))) s = word(LENGTH tms) /\
           read (memory :> bytes64 (word_add stack (word 24))) s = word slots /\
           read (memory :> bytes64 (word_add stack (word 32))) s = base /\
           read (memory :> bytes64 (word_add stack (word 40))) s = word(LENGTH ts) /\
           read (memory :> bytes64 (word_add stack (word 48))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 56))) s = heads /\
           read (memory :> bytes64 (word_add stack (word 64))) s = nb /\
           read (memory :> bytes64 (word_add stack (word 72))) s = word(LENGTH ns) /\
           read (memory :> bytes64 (word_add stack (word 80))) s = word nc /\
           read (memory :> bytes64 (word_add stack (word 88))) s = nh /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);tb] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena tb tys s /\
           ht_storage (ht_hash nc) ns nb s /\ ht_heads (ht_hash nc) ns nh (2 EXP 28) s /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s /\
           ht_arena mb tms s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_variable_post names types nodes us vs ns ts bs nb nc nh mb slots cap base heads s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32));
                  memory :> bytes64 (word_sub stack (word 40));
                  memory :> bytes64 (word_sub stack (word 48))] ,,
       MAYCHANGE [memory :> bytes(nb,16*nc);memory :> bytes(nh,8*(2 EXP 28));
                  memory :> bytes(base,16*cap);memory :> bytes(heads,8*(2 EXP 28));
                  memory :> bytes(mb,8*slots)])`;;

(* Both variants resolve the same d-shaped payload. The variable and
   constant namespace bytes affect only the name returned to ht_atom. *)
let ht_run_variable spec code exec post name_mc contract extra result symbol_post written =
  let tagged = vsubst [written,`text:string`] in
  prove (spec,
  REWRITE_TAC[ALL;ALLPAIRS;fst exec;C_ARGUMENTS;SOME_FLAGS;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena;HT_STORAGE;ht_heads] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC exec [1;2;3] THEN HT_PAIR_STACK_TAC THEN
  X86_SUBROUTINE_SIM_TAC
   (code,exec,252,ht_fetch_mc,
    REWRITE_RULE[ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND;ht_arena] HT_FETCH_SUBROUTINE)
   [`bs:byte list`;`a:int64`;`tbl:int64`;`tys:int64 list`;`tb:int64`;
    `pc + 252`;`word_sub stack (word 16):int64`;`word(pc+11):int64`] 4 THEN
  HT_PAIR_STACK_TAC THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`us:type list`;
                `ks:int64 list`;`tys:int64 list`;`bs:byte list`;`s4:x86state`] HT_TYPED_FETCH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (X_CHOOSE_THEN `typeid:num` (X_CHOOSE_THEN `ty:type` (X_CHOOSE_THEN `ds:byte list`
     (X_CHOOSE_THEN `zs:byte list` STRIP_ASSUME_TAC))))) THENL
   [X86_STEPS_TAC exec [5] THEN HT_PAIR_STACK_TAC THEN
    X86_STEPS_TAC exec (6--9) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[post];ALL_TAC] THEN
  X86_STEPS_TAC exec [5] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC exec [6] THEN
  FIRST_ASSUM (fun th -> let c = MATCH_MP HT_TYPED_SPACE th in
    ASSUME_TAC(CONJUNCT1 c) THEN RULE_ASSUM_TAC (REWRITE_RULE[CONJUNCT2 c])) THEN
  X86_STEPS_TAC exec (7--15) THEN HT_PAIR_STACK_TAC THEN
  SUBGOAL_THEN
   `word_sub (word_add a (word (LENGTH (APPEND (ds:byte list) zs))))
             (word (LENGTH zs)):int64 = word_add a (word(LENGTH ds))`
   (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
   [REWRITE_TAC[LENGTH_APPEND;WORD_ADD] THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  SUBGOAL_THEN `ht_input s15 (word_add a (word(LENGTH (ds:byte list)))) (zs:byte list)`
   (ASSUME_TAC o REWRITE_RULE[ht_input]) THENL
   [UNDISCH_TAC `read (memory :> bytelist(a,LENGTH (bs:byte list))) s15 = bs` THEN
    ASM_REWRITE_TAC[GSYM ht_input;HT_INPUT_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:int64 n. nonoverlapping (u,n) (a:int64,LENGTH(bs:byte list))
      ==> nonoverlapping (word_add a (word(LENGTH (ds:byte list))),LENGTH(zs:byte list)) (u,n)`
    (fun th -> MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP th (ASSUME t)))
      [`nonoverlapping (word_sub stack (word 48):int64,48) (a:int64,LENGTH(bs:byte list))`;
       `nonoverlapping (nb:int64,16*nc) (a:int64,LENGTH(bs:byte list))`;
       `nonoverlapping (nh:int64,8*2 EXP 28) (a:int64,LENGTH(bs:byte list))`]) THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (code,exec,571,name_mc,
       REWRITE_RULE[ht_input;HT_STORAGE;ht_heads] contract)
   ([`names:num->string->bool`] @ extra @ [`zs:byte list`;`word_add a (word(LENGTH (ds:byte list))):int64`;
    `ns:int64 list`;`nb:int64`;`nc:num`;`nh:int64`;`pc + 571`;
    `word_sub stack (word 16):int64`;`word(pc+54):int64`]) 16 THEN
  HT_ARGS_STACK_TAC THEN
  UNDISCH_TAC result THEN
  ASM_CASES_TAC `val(read RAX s16) = 0` THEN ASM_REWRITE_TAC[symbol_post] THEN
  UNDISCH_TAC `bs = APPEND (ds:byte list) zs` THEN
  DISCH_THEN (fun th -> REWRITE_TAC[GSYM th] THEN ASSUME_TAC th) THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `read RAX s16 = word 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM VAL_EQ_0];ALL_TAC] THEN
    X86_STEPS_TAC exec [17] THEN HT_PAIR_STACK_TAC THEN
    X86_STEPS_TAC exec (18--21) THEN ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[post] THEN CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN DISJ1_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    FIRST_X_ASSUM (DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [DISJ1_TAC THEN
      REWRITE_TAC[GSYM (ASSUME `bs = APPEND (ds:byte list) zs`)] THEN
      REWRITE_TAC[ASSUME `!vs tag. ht_read_tmline us vs (CONS tag (MAP val (bs:byte list))) =
                           ht_typed_node vs tag ty (MAP val (zs:byte list))`] THEN
      ASM_REWRITE_TAC[HT_TYPED_VARIABLE;ht_symbol;MAP;LET_DEF;LET_END_DEF;ht_bind];
      DISJ2_TAC THEN ASM_REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC];ALL_TAC] THEN
  STRIP_TAC THEN
  ABBREV_TAC `id = val(read RAX s16)` THEN
  SUBGOAL_THEN `read RAX s16 = word id /\ read RDX s16 = word(LENGTH(ks':int64 list))`
      STRIP_ASSUME_TAC THENL [EXPAND_TAC "id" THEN ASM_REWRITE_TAC[WORD_VAL];ALL_TAC] THEN
  SUBGOAL_THEN `val(word id:int64) = id /\ ~(id=0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "id" THEN REWRITE_TAC[WORD_VAL];ASM_REWRITE_TAC[]];ALL_TAC] THEN
  UNDISCH_TAC `LENGTH (ks':int64 list) = val(read RDX s16)` THEN DISCH_THEN(K ALL_TAC) THEN
  UNDISCH_TAC `val(read RAX s16) = id` THEN DISCH_THEN(K ALL_TAC) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_dictionary;HT_STORAGE;ht_heads]) THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  X86_STEPS_TAC exec [17] THEN HT_PAIR_STACK_TAC THEN
  X86_STEPS_TAC exec (18--26) THEN
  SUBGOAL_THEN `id <= LENGTH(ks':int64 list)` ASSUME_TAC THENL
   [ACCEPT_TAC(CONJUNCT2(MATCH_MP HT_GRAPH_BOUND
       (CONJ (ASSUME `ht_graph ht_namekey names' ks'`)
             (ASSUME (tagged `(names':num->string->bool) id text`)))));ALL_TAC] THEN
  SUBGOAL_THEN (tagged `ht_dag names' types nodes ts /\
                ht_key names' types nodes (ht_pack 0 id typeid) (Var text ty)`)
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HT_DAG_EXTEND THEN
      MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      FIRST_ASSUM (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[ht_graph]);
      REWRITE_TAC[ht_key;ht_wt] THEN MAP_EVERY EXISTS_TAC [`0`;`id:num`;`typeid:num`] THEN
      ASM_REWRITE_TAC[ht_shape] THEN ASM_ARITH_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `word_add (word_shl (word id) 31) (word typeid) = ht_pack 0 id typeid`
    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[MULT_CLAUSES;WORD_VAL;th])) THENL
   [REWRITE_TAC[ht_pack;WORD_SHL_WORD;GSYM WORD_ADD;MULT_CLAUSES;ADD_CLAUSES] THEN
    AP_TERM_TAC THEN ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN (tagged `(types:num->type->bool) typeid (typeof (Var text ty))`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[typeof];ALL_TAC] THEN
  SUBGOAL_THEN `val(ht_pack 0 id typeid) < 2 EXP 63` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_LOWER_PACK THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (code,exec,96,ht_atom_mc,REWRITE_RULE[ht_arena;HT_STORAGE;ht_heads] HT_ATOM_TERM)
   [`names':num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
    `vs:term list`;`ts:int64 list`;tagged `Var text ty`;`ht_pack 0 id typeid`;`typeid:num`;
    `base:int64`;`cap:num`;`heads:int64`;`mb:int64`;`tms:int64 list`;`slots:num`;
    `pc + 96`;`stack:int64`;`ra:int64`] 27 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[post] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
   [`names':num->string->bool`;`ks':int64 list`;`text:string`;`ty:type`] THEN
  REWRITE_TAC[GSYM (ASSUME `bs = APPEND (ds:byte list) zs`)] THEN
  REWRITE_TAC[ASSUME `!vs tag. ht_read_tmline us vs (CONS tag (MAP val (bs:byte list))) =
                           ht_typed_node vs tag ty (MAP val (zs:byte list))`] THEN
  ASM_REWRITE_TAC[HT_TYPED_VARIABLE;ht_bind;ht_dictionary;HT_STORAGE;ht_heads] THEN
  REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  ASM_ARITH_TAC);;

let HT_VARIABLE_DECLARATION = ht_run_variable ht_variable_spec ht_variable_mc HT_VARIABLE_EXEC
  ht_variable_post ht_name_mc HT_NAME_CONTRACT []
  `ht_symbol_post names (ns:int64 list) (zs:byte list) nc nb nh s16`
  ht_symbol_post `text:string`;;
