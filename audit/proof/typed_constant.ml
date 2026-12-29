(* The shared symbol check exposes the definition and the guarded
   substitution. Relate this evidence to the current extended signature. *)
needs "../../proof/typed_decl.ml";;
needs "../../proof/outer_checked_slot.ml";;

let HT_TD_NONSPECIAL = prove
 (`!ds name ty. ht_signature ds /\ MEM (name,ty) (ht_symbols ds)
    ==> ~(name = "=") /\ ~(name = "@")`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_signature;ht_symbols;MEM;MEM_APPEND] THEN
  STRUCT_CASES_TAC (SPEC `h:ht_entry` (cases "ht_entry")) THEN
  ASM_REWRITE_TAC[ht_schemes;ht_can_declare;ht_symbol_fresh;MEM;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_MESON_TAC[]);;

let HT_TD_ORIGIN = prove
 (`!env name rhs. ht_origin env name = SOME rhs ==> MEM (name,rhs) env`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_origin;option_DISTINCT;MEM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[option_INJ] THEN
  ASM_MESON_TAC[PAIR]);;

let HT_TD_SYMBOL_INSTANCE = prove
 (`!ds name ty. ht_signature ds /\ ht_type_ok (ht_arity ds) ty /\
      ht_guarded_origin (ht_td_env ds) name ty ==> ht_symbol_instance ds name ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_guarded_origin] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[HT_TD_ENV_MEMBER] o MATCH_MP HT_TD_ORIGIN) THEN
  SUBGOAL_THEN `MEM (name,typeof rhs) (ht_symbols ds)` ASSUME_TAC THENL
   [REWRITE_TAC[HT_SYMBOLS_MEMBER] THEN EXISTS_TAC `HDefine name rhs` THEN
    ASM_REWRITE_TAC[ht_schemes;MEM];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP (MATCH_MP HT_SIGNATURE_SCHEMES (ASSUME `ht_signature ds`))) THEN
  REWRITE_TAC[ht_symbol_instance;GSYM EX_MEM] THEN EXISTS_TAC `name:string,typeof rhs` THEN
  ASM_SIMP_TAC[FST;SND;HT_INSTANCE_OF;HT_GUARDED_PROPER]);;

let HT_TD_SYMBOL_NAME = prove
 (`!ds name ty rest. ht_signature ds /\ ht_symbol_instance ds name ty /\
    ht_symbol rest = SOME name ==> ~(rest = [61]) /\ ~(rest = [64])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_symbol_instance;GSYM EX_MEM;EXISTS_PAIR_THM;FST;SND] THEN
  STRIP_TAC THEN SUBGOAL_THEN `~(name = "=") /\ ~(name = "@")` MP_TAC THENL
   [ASM_MESON_TAC[HT_TD_NONSPECIAL];ALL_TAC] THEN
  SUBGOAL_THEN `ht_text "=" = [61] /\ ht_text "@" = [64]` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ht_text;ht_ascii;MAP] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  ASM_MESON_TAC[HT_SYMBOL;HT_TEXT]);;

let ht_td_constant = new_definition
 `ht_td_constant ds tys tms args tm <=>
    ht_full_term tys tms (CONS 99 args) = SOME tm /\ ht_wt tm /\ ht_in_language ds tm`;;

let HT_TD_CONSTANT = prove
 (`!ds tys tms args tm name ty.
    ht_signature ds /\ ALL (ht_type_ok (ht_arity ds)) tys /\
    ht_read_qualified (word 99) tys tms args = SOME tm /\
    tm = Var (ht_const name) ty /\ ht_symbol_instance ds name ty ==>
    ht_td_constant ds tys tms args tm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_READ_QUALIFIED;HT_QUALIFY_TAGS;ht_const;GSYM ALL_EL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `rest:num list`
     (X_CHOOSE_THEN `n:string` STRIP_ASSUME_TAC))) STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `n:string = name /\ EL i tys = (ty:type)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[term_INJ;CONS_11];ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_INDEX o GEN_REWRITE_RULE I [HT_READ_INDEX]) THEN
  SUBGOAL_THEN `ht_type_ok (ht_arity ds) ty` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`ds:ht_entry list`;`name:string`;`ty:type`;`rest:num list`] HT_TD_SYMBOL_NAME) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];STRIP_TAC] THEN
  SUBST_ALL_TAC (ASSUME `n:string = name`) THEN
  ASM_REWRITE_TAC[ht_td_constant;ht_full_term;ht_full_node;ht_bind;ht_wt;ht_const;typeof;ht_in_language;ARITH] THEN
  DISJ2_TAC THEN EXISTS_TAC `name:string` THEN ASM_REWRITE_TAC[]);;

let HT_TD_CONSTANT_RECORD = prove
 (`!ds tys tms db labels req args tm.
    ht_td_constant ds tys tms args tm ==>
    ht_full_record (ht_task_policy job) (CONS 99 args) (ds,tys,tms,db,labels,req) =
      SOME(ds,tys,CONS tm tms,db,labels,req)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_constant] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_full_record;ht_kind;NOT_CONS_NIL;HD;ARITH;ht_bind]);;

let HT_TD_PERMITS = prove
 (`!ds tys tms args.
    ht_signature ds /\ ALL (ht_type_ok (ht_arity ds)) tys ==>
    ht_oq_permits (ht_td_env ds) tys tms args (ht_td_constant ds tys tms args)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_oq_permits] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_TD_CONSTANT THEN MAP_EVERY EXISTS_TAC [`name:string`;`ty:type`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_TD_SYMBOL_INSTANCE THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HT_READ_QUALIFIED]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_INDEX o GEN_REWRITE_RULE I [HT_READ_INDEX]) THEN
  ASM_MESON_TAC[GSYM ALL_EL;term_INJ]);;

let ht_td_insert_spec =
 `!pc stack ra layout symbols nc home body classes ds tys tms prior old a bs.
    ht_oq_space pc stack layout symbols nc /\ ht_place layout home body classes /\
    ht_signature ds /\ ALL (ht_type_ok (ht_arity ds)) tys /\
    ht_wrapper_space layout ht_wrapq_mc (pc+1328) (word_sub stack (word 8)) a bs classes ==>
    ensures x86
     (\s. ht_oq_fixed pc stack ra layout symbols nc (ht_td_env ds) tms s /\
          read RBX s = FST layout /\ read RIP s = word(pc+1328) /\
          read RSP s = word_sub stack (word 8) /\ read R14 s = word 99 /\
          read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+209) /\
          read RDI s = a /\ read RSI s = word(LENGTH bs) /\
          read (memory :> bytes64 (word_add (FST layout) (word 144))) s = classes /\
          ht_input s a bs /\ ht_digits classes s /\ ht_shorts classes s /\ ht_known prior old layout tys tms s)
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          (read RAX t = word 0 \/
           ?tm. ht_td_constant ds tys tms (MAP val bs) tm /\
                ht_known prior old layout tys (CONS tm tms) t))
     (\s t. ht_claim_regs s t /\ ht_protected (CONS (ht_visit_area stack,3145728) (ht_writable layout (word_sub stack (word 8)))) s t)`;;

let HT_TD_INSERT = prove
 (ht_td_insert_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;mk_var("layout",type_of ht_layout_tm);
     `symbols:int64`;`nc:num`;`home:num`;`body:int64`;`classes:int64`;`ht_td_env ds`;
     `tys:type list`;`tms:term list`;`prior:num->type->bool`;`old:num->term->bool`;
     `a:int64`;`bs:byte list`;`ht_td_constant ds tys tms (MAP val (bs:byte list))`] HT_OQ_INSERT) THEN
  ASM_SIMP_TAC[HT_TD_PERMITS]);;
