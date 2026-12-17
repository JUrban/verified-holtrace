(* From the bytes of a complete e payload to a canonical term ID. *)
needs "../../proof/comb.ml";;

let HT_COMB_TYPED = prove
 (`!names types nodes ks fn arg ty bs a tbl tys tb tms mb t p q tybase i j f x y base ts cap heads pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    ht_dag names types nodes ts /\ nodes i fn /\ nodes j arg /\
    types f (typeof fn) /\ types x (typeof arg) /\ types y ty /\
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tys <= 2 EXP 61 /\ LENGTH tms <= 2 EXP 61 /\
    ht_read_args (LENGTH tys) (LENGTH tms) (MAP val bs) = SOME(t,p,q) /\
    EL t tys = word y /\ EL p tms = ht_ref i f /\ EL q tms = ht_ref j x /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    ALL (nonoverlapping (word_sub stack (word 88),88))
      [(word pc,LENGTH ht_combine_mc);(a,LENGTH bs);(tbl,512);(tb,8 * LENGTH tys);
       (mb,8 * LENGTH tms);(tybase,16*LENGTH ks)] /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_combine_mc);(word_sub stack (word 88),144)]
                              [(base,16*cap);(heads,8*(2 EXP 24))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_combine_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = mb /\
           read (memory :> bytes64 (word_add stack (word 16))) s = tybase /\
           read (memory :> bytes64 (word_add stack (word 24))) s = base /\
           read (memory :> bytes64 (word_add stack (word 32))) s = word(LENGTH ts) /\
           read (memory :> bytes64 (word_add stack (word 40))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 48))) s = heads /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);tb;word(LENGTH tms)] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
           ht_arena tb tys s /\ ht_arena mb tms s /\
           ht_storage ht_hash ks tybase s /\
           ht_storage ht_hash ts base s /\ ht_heads ht_hash ts heads (2 EXP 24) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RDX s = word y /\
           ht_intern_result ht_hash ts base heads (2 EXP 24)
            (if Comb fn arg has_type ty then ht_intern ht_hash cap ts (ht_pack 2 i j) else NONE) s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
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
                  memory :> bytes64 (word_sub stack (word 80));
                  memory :> bytes64 (word_sub stack (word 88));
                  memory :> bytes64 (word_add heads (word(8*ht_hash (ht_pack 2 i j))))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC (REWRITE_RULE[HT_DAG_GRAPH] th)) THEN
  SUBGOAL_THEN `welltyped fn /\ welltyped arg` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_DAG_WT];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (ts:int64 list) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `0 < f /\ i < 2 EXP 31 /\ j < 2 EXP 31 /\
                  f < 2 EXP 31 /\ x < 2 EXP 31 /\ y < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];ALL_TAC] THEN
  MP_TAC(SPEC `f:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> ASSUME_TAC th THEN ASM_ARITH_TAC)
    (X_CHOOSE_THEN `l:num` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUC_SUB1]) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add tybase (word(16*l)))) s =
       ht_pack 2 x y <=> Comb fn arg has_type ty` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HT_COMB_TYPE] THEN
    MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;
         `SUC l`;`x:num`;`y:num`;`typeof fn`;`typeof arg`;`ty:type`;
         `ht_hash:int64->num`;`tybase:int64`;`s:x86state`] HT_FUN_READ) THEN
    ASM_REWRITE_TAC[SUC_SUB1];ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word_sub stack (word 88):int64,88)
     (word_add tybase (word (16*l)):int64,8)` ASSUME_TAC THENL
   [SUBGOAL_THEN `l < LENGTH (ks:int64 list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_GRAPH_BOUND;LE_SUC_LT];ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ALL]) THEN REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`bs:byte list`;`a:int64`;`tbl:int64`;`tys:int64 list`;`tb:int64`;
      `tms:int64 list`;`mb:int64`;`t:num`;`p:num`;`q:num`;`tybase:int64`;`i:num`;`j:num`;`l:num`;`x:num`;`y:num`;
      `read (memory :> bytes64 (word_add tybase (word(16*l)))) s`;
      `base:int64`;`ts:int64 list`;`cap:num`;`heads:int64`;
      `pc:num`;`stack:int64`;`ra:int64`] HT_COMB_VALID) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ensures;ALL;SUC_SUB1] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
  ASM_REWRITE_TAC[]);;

let HT_COMB_PARSE = prove
 (`!tys tms xs. ht_read_tmline tys tms (CONS 101 xs) =
    ht_bind (ht_read_args (LENGTH tys) (LENGTH tms) xs)
      (\p. let tm = Comb (EL (FST(SND p)) tms) (EL (SND(SND p)) tms) in
           if tm has_type (EL (FST p) tys) then SOME tm else NONE)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC (prove
   (`!x y:A option. (!v. x = SOME v <=> y = SOME v) ==> x = y`,
    MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
     [MATCH_MP_TAC option_INDUCT; GEN_TAC THEN MATCH_MP_TAC option_INDUCT] THEN
    MESON_TAC[option_DISTINCT])) THEN
  REWRITE_TAC[HT_READ_TMLINE;ht_tmline;CONS_11;HT_BIND;EXISTS_PAIR_THM;
              HT_READ_ARGS;LET_DEF;LET_END_DEF;HT_OPTION_GUARD;option_INJ;
              GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2;ARITH_EQ] THEN
  MESON_TAC[]);;

let ht_type_slot = new_definition
 `ht_type_slot types (ty:type) w <=> ?i. types i ty /\ w = (word i:int64)`;;

let ht_comb_post = new_definition
 `ht_comb_post names types nodes ts result cap base heads s <=>
    (if val(read RAX s) = 0 then
       (result = NONE \/ LENGTH ts = cap) /\
       ht_dictionary ht_hash cap base heads (2 EXP 24) ts s
     else
       ?tm ts' nodes'. result = SOME tm /\
         ht_dictionary ht_hash cap base heads (2 EXP 24) ts' s /\
         ht_dag names types nodes' ts' /\ nodes' (val(read RAX s)) tm /\
         types (val(read RDX s)) (typeof tm) /\
         (!i x. nodes i x ==> nodes' i x) /\
         (LENGTH ts' = LENGTH ts \/ LENGTH ts' = SUC(LENGTH ts)))`;;

let ht_comb_changes = new_definition
 `ht_comb_changes stack base cap heads =
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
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
                  memory :> bytes64 (word_sub stack (word 80));
                  memory :> bytes64 (word_sub stack (word 88))] ,,
       MAYCHANGE [memory :> bytes(heads,8*(2 EXP 24));
                  memory :> bytes(base,16*cap)])`;;

let HT_COMB_FRAME_ACCEPT = prove
 (`!stack base cap heads i j.
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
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
                  memory :> bytes64 (word_sub stack (word 80));
                  memory :> bytes64 (word_sub stack (word 88));
                  memory :> bytes64 (word_add heads (word(8*ht_hash (ht_pack 2 i j))))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])
      subsumed ht_comb_changes stack base cap heads`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_comb_changes;SOME_FLAGS] THEN
  ASSUME_TAC(SPEC `ht_pack 2 i j` HT_HASH_BOUND) THEN
  SUBSUMED_MAYCHANGE_TAC);;

let HT_COMB_FRAME_REJECT = prove
 (`!stack base cap heads.
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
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
                  memory :> bytes64 (word_sub stack (word 80));
                  memory :> bytes64 (word_sub stack (word 88))])
      subsumed ht_comb_changes stack base cap heads`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_comb_changes;SOME_FLAGS] THEN
  SUBSUMED_MAYCHANGE_TAC);;

let HT_COMB_OUTPUT = prove
 (`!names types nodes ts ty y fn arg i j base heads cap s.
    ht_dag names types nodes ts /\ nodes i fn /\ nodes j arg /\
    types y ty /\ y < 2 EXP 31 /\ LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    read RDX s = word y /\
    ht_intern_result ht_hash ts base heads (2 EXP 24)
       (if Comb fn arg has_type ty then ht_intern ht_hash cap ts (ht_pack 2 i j) else NONE) s
    ==> ht_comb_post names types nodes ts
          (if Comb fn arg has_type ty then SOME (Comb fn arg) else NONE) cap base heads s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(read RDX s) = y` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
      `ts:int64 list`;`i:num`;`j:num`;`fn:term`;`arg:term`;`ty:type`;
      `cap:num`;`base:int64`;`heads:int64`;`s:x86state`] HT_APPLY_POST) THEN
  ASM_REWRITE_TAC[ht_apply_post;ht_comb_post] THEN
  ASM_CASES_TAC `val(read RAX s) = 0` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  STRIP_TAC THEN EXISTS_TAC `Comb fn arg` THEN
  MAP_EVERY EXISTS_TAC [`ts':int64 list`;`nodes':num->term->bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[WELLTYPED_LEMMA]);;

let HT_COMB_UPDATE = prove
 (`!names types nodes ks fn arg ty bs a tbl tys tb tms mb t p q tybase i j f x y base ts cap heads pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    ht_dag names types nodes ts /\ nodes i fn /\ nodes j arg /\
    types f (typeof fn) /\ types x (typeof arg) /\ types y ty /\
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tys <= 2 EXP 61 /\ LENGTH tms <= 2 EXP 61 /\
    ht_read_args (LENGTH tys) (LENGTH tms) (MAP val bs) = SOME(t,p,q) /\
    EL t tys = word y /\ EL p tms = ht_ref i f /\ EL q tms = ht_ref j x /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    ALL (nonoverlapping (word_sub stack (word 88),88))
      [(word pc,LENGTH ht_combine_mc);(a,LENGTH bs);(tbl,512);(tb,8 * LENGTH tys);
       (mb,8 * LENGTH tms);(tybase,16*LENGTH ks)] /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_combine_mc);(word_sub stack (word 88),144)]
                              [(base,16*cap);(heads,8*(2 EXP 24))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_combine_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = mb /\
           read (memory :> bytes64 (word_add stack (word 16))) s = tybase /\
           read (memory :> bytes64 (word_add stack (word 24))) s = base /\
           read (memory :> bytes64 (word_add stack (word 32))) s = word(LENGTH ts) /\
           read (memory :> bytes64 (word_add stack (word 40))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 48))) s = heads /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);tb;word(LENGTH tms)] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
           ht_arena tb tys s /\ ht_arena mb tms s /\
           ht_storage ht_hash ks tybase s /\
           ht_storage ht_hash ts base s /\ ht_heads ht_hash ts heads (2 EXP 24) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_comb_post names types nodes ts
            (if Comb fn arg has_type ty then SOME (Comb fn arg) else NONE) cap base heads s)
      (ht_comb_changes stack base cap heads)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`stack:int64`;`base:int64`;`cap:num`;`heads:int64`;`i:num`;`j:num`]
    HT_COMB_FRAME_ACCEPT) THEN
  DISCH_THEN (fun th -> MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC (lhand(concl th)) THEN REWRITE_TAC[th]) THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RDX s = word y /\
         ht_intern_result ht_hash ts base heads (2 EXP 24)
            (if Comb fn arg has_type ty then ht_intern ht_hash cap ts (ht_pack 2 i j) else NONE) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_COMB_OUTPUT THEN MAP_EVERY EXISTS_TAC [`y:num`;`i:num`;`j:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];
    MATCH_MP_TAC (SPECL [`names:num->string->bool`;`types:num->type->bool`;
      `nodes:num->term->bool`] HT_COMB_TYPED) THEN
    MAP_EVERY EXISTS_TAC [`t:num`;`p:num`;`q:num`;`f:num`;`x:num`] THEN ASM_REWRITE_TAC[]]);;

let HT_COMB_MALFORMED = prove
 (`!names types nodes ks bs a tbl tys tb tms mb tybase base ts cap heads pc stack ra.
    ht_dag names types nodes ts /\
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tys <= 2 EXP 61 /\ LENGTH tms <= 2 EXP 61 /\
    ht_read_args (LENGTH tys) (LENGTH tms) (MAP val bs) = NONE /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    ALL (nonoverlapping (word_sub stack (word 88),88))
      [(word pc,LENGTH ht_combine_mc);(a,LENGTH bs);(tbl,512);(tb,8 * LENGTH tys);
       (mb,8 * LENGTH tms);(tybase,16*LENGTH ks)] /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_combine_mc);(word_sub stack (word 88),144)]
                              [(base,16*cap);(heads,8*(2 EXP 24))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_combine_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = mb /\
           read (memory :> bytes64 (word_add stack (word 16))) s = tybase /\
           read (memory :> bytes64 (word_add stack (word 24))) s = base /\
           read (memory :> bytes64 (word_add stack (word 32))) s = word(LENGTH ts) /\
           read (memory :> bytes64 (word_add stack (word 40))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 48))) s = heads /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);tb;word(LENGTH tms)] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
           ht_arena tb tys s /\ ht_arena mb tms s /\
           ht_storage ht_hash ks tybase s /\
           ht_storage ht_hash ts base s /\ ht_heads ht_hash ts heads (2 EXP 24) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_comb_post names types nodes ts NONE cap base heads s)
      (ht_comb_changes stack base cap heads)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`stack:int64`;`base:int64`;`cap:num`;`heads:int64`] HT_COMB_FRAME_REJECT) THEN
  DISCH_THEN (fun th -> MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    EXISTS_TAC (lhand(concl th)) THEN REWRITE_TAC[th]) THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0 /\
         ht_storage ht_hash ts base s /\ ht_heads ht_hash ts heads (2 EXP 24) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ht_comb_post;VAL_WORD_0;ht_dictionary] THEN ASM_MESON_TAC[ht_dag];
    ALL_TAC] THEN
  ENSURES_PRECONDITION_TAC
    `\s. bytes_loaded s (word pc) ht_combine_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = mb /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);tb;word(LENGTH tms)] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
           ht_arena tb tys s /\ ht_arena mb tms s /\
           ht_storage ht_hash ts base s /\ ht_heads ht_hash ts heads (2 EXP 24) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MESON_TAC[];MATCH_MP_TAC HT_COMB_INVALID THEN
    EXISTS_TAC `cap:num` THEN ASM_REWRITE_TAC[ALL] THEN ASM_MESON_TAC[ALL]]);;

let HT_COMB_REFS = prove
 (`!types nodes tys tms us vs xs t p q.
    ht_entries (ht_type_slot types) us tys /\
    ht_entries (ht_reference types nodes) vs tms /\
    ht_read_args (LENGTH tys) (LENGTH tms) xs = SOME(t,p,q) ==>
    ?i j f x y.
      nodes i (EL p vs) /\ nodes j (EL q vs) /\
      types f (typeof (EL p vs)) /\ types x (typeof (EL q vs)) /\ types y (EL t us) /\
      EL t tys = word y /\ EL p tms = ht_ref i f /\ EL q tms = ht_ref j x`,
  REWRITE_TAC[ht_entries;HT_READ_ARGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_INDEX) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o MATCH_MP HT_INDICES) THEN
  SUBGOAL_THEN `ht_type_slot types (EL t us) (EL t tys) /\
                ht_reference types nodes (EL p vs) (EL p tms) /\
                ht_reference types nodes (EL q vs) (EL q tms)` MP_TAC THENL
   [ASM_MESON_TAC[];REWRITE_TAC[ht_type_slot;ht_reference] THEN MESON_TAC[]]);;

let HT_COMB_DECLARATION = prove
 (`!names types nodes ks us vs bs a tbl tys tb tms mb tybase base ts cap heads pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    ht_dag names types nodes ts /\
    ht_entries (ht_type_slot types) us tys /\
    ht_entries (ht_reference types nodes) vs tms /\
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH tys <= 2 EXP 61 /\ LENGTH tms <= 2 EXP 61 /\
    LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    ALL (nonoverlapping (word_sub stack (word 88),88))
      [(word pc,LENGTH ht_combine_mc);(a,LENGTH bs);(tbl,512);(tb,8 * LENGTH tys);
       (mb,8 * LENGTH tms);(tybase,16*LENGTH ks)] /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 24)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_combine_mc);(word_sub stack (word 88),144)]
                              [(base,16*cap);(heads,8*(2 EXP 24))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_combine_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = mb /\
           read (memory :> bytes64 (word_add stack (word 16))) s = tybase /\
           read (memory :> bytes64 (word_add stack (word 24))) s = base /\
           read (memory :> bytes64 (word_add stack (word 32))) s = word(LENGTH ts) /\
           read (memory :> bytes64 (word_add stack (word 40))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 48))) s = heads /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);tb;word(LENGTH tms)] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\
           ht_arena tb tys s /\ ht_arena mb tms s /\
           ht_storage ht_hash ks tybase s /\
           ht_storage ht_hash ts base s /\ ht_heads ht_hash ts heads (2 EXP 24) s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_comb_post names types nodes ts
            (ht_read_tmline us vs (CONS 101 (MAP val bs))) cap base heads s)
      (ht_comb_changes stack base cap heads)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_COMB_PARSE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (us:type list) = LENGTH (tys:int64 list) /\
                LENGTH (vs:term list) = LENGTH (tms:int64 list)`
    (fun th -> REWRITE_TAC[th]) THENL [ASM_MESON_TAC[ht_entries];ALL_TAC] THEN
  ASM_CASES_TAC `ht_read_args (LENGTH(tys:int64 list)) (LENGTH(tms:int64 list))
                              (MAP val (bs:byte list)) = NONE` THENL
   [ASM_REWRITE_TAC[ht_bind] THEN MATCH_MP_TAC HT_COMB_MALFORMED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t p q. ht_read_args (LENGTH(tys:int64 list)) (LENGTH(tms:int64 list))
                              (MAP val (bs:byte list)) = SOME(t,p,q)`
    (REPEAT_TCL CHOOSE_THEN ASSUME_TAC) THENL
   [UNDISCH_TAC `~(ht_read_args (LENGTH(tys:int64 list)) (LENGTH(tms:int64 list))
                              (MAP val (bs:byte list)) = NONE)` THEN
    SPEC_TAC (`ht_read_args (LENGTH(tys:int64 list)) (LENGTH(tms:int64 list))
                              (MAP val (bs:byte list))`,`r:(num#num#num)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`types:num->type->bool`;`nodes:num->term->bool`;
      `tys:int64 list`;`tms:int64 list`;`us:type list`;`vs:term list`;
      `MAP val (bs:byte list)`;`t:num`;`p:num`;`q:num`] HT_COMB_REFS) THEN
  ASM_REWRITE_TAC[ht_bind;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_COMB_UPDATE THEN
  MAP_EVERY EXISTS_TAC [`t:num`;`p:num`;`q:num`;`i:num`;`j:num`;`f:num`;`x:num`;`y:num`] THEN
  ASM_REWRITE_TAC[]);;
