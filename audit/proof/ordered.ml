(* The loop need only compare consecutive rows. Transitivity supplies
   the all-later comparison in the reference declaration check. *)
needs "../../proof/ordered_code.ml";;

let HT_EARLIER_TRANS = prove
 (`!xs ys zs. ht_earlier xs ys /\ ht_earlier ys zs ==> ht_earlier xs zs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `ys:num list` list_CASES) THEN
  STRUCT_CASES_TAC (ISPEC `zs:num list` list_CASES) THEN
  REWRITE_TAC[ht_earlier;NOT_CONS_NIL;HD;TL] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY (DISJ1_TAC THEN ASM_ARITH_TAC THEN NO_TAC) THEN ASM_MESON_TAC[]);;

let HT_ORDERED_STEP = prove
 (`!x y ys. ht_ordered_names (CONS x (CONS y ys)) <=>
      ht_earlier (ht_text x) (ht_text y) /\ ht_ordered_names (CONS y ys)`,
  REWRITE_TAC[ht_ordered_names;ALL;GSYM ALL_MEM] THEN MESON_TAC[HT_EARLIER_TRANS]);;

let ht_ord_data = new_recursive_definition list_RECURSION
 `(ht_ord_data ([]:string list) (buf:int64) (s:x86state) <=> T) /\
  (ht_ord_data (CONS v vs) buf s <=>
    (?a bs. read (memory :> bytes64 buf) s = a /\
            read (memory :> bytes64 (word_add buf (word 8))) s = word(LENGTH bs) /\
            ht_input s a bs /\ LENGTH bs < 2 EXP 64 /\ MAP val bs = ht_text v) /\
    ht_ord_data vs (word_add buf (word 16)) s)`;;

let HT_ORD_ROWS = prove
 (`!vs a xs buf s. LENGTH xs < 2 EXP 64 /\ ht_ds_rows a xs vs buf s ==> ht_ord_data vs buf s`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_ds_rows;ht_ord_data;HT_SYMBOL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_THEN `(xs:byte list) = APPEND bs (CONS (word 93) zs)`
    SUBST_ALL_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_APPEND;LENGTH]) THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`word_add a (word(SUC(LENGTH(bs:byte list)))):int64`;`zs:byte list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let HT_ORD_DATA_KEEP = prove
 (`!vs buf s t. ht_ord_data vs buf s /\ read memory t = read memory s ==> ht_ord_data vs buf t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_ord_data;ht_input;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]]);;

let HT_ORD_PAIR = prove
 (`!x y ys buf s. ht_ord_data (CONS x (CONS y ys)) buf s ==>
     ht_ord_data (CONS y ys) (word_add buf (word 16)) s /\
     ?a b xs zs. read (memory :> bytes64 buf) s = a /\
       read (memory :> bytes64 (word_add buf (word 8))) s = word(LENGTH xs) /\
       read (memory :> bytes64 (word_add buf (word 16))) s = b /\
       read (memory :> bytes64 (word_add buf (word 24))) s = word(LENGTH zs) /\
       ht_input s a xs /\ ht_input s b zs /\ LENGTH xs < 2 EXP 64 /\ LENGTH zs < 2 EXP 64 /\
       MAP val xs = ht_text x /\ MAP val zs = ht_text y`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC o
    GEN_REWRITE_RULE I [ht_ord_data]) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_ord_data]) THEN
  MAP_EVERY EXISTS_TAC [`a:int64`;`a':int64`;`bs:byte list`;`bs':byte list`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH]) THEN ASM_REWRITE_TAC[ARITH]);;

let ht_ord_mem = [ht_input;bytes_loaded;READ_COMPONENT_COMPOSE];;

let ht_ord_step_spec =
 `!x y ys buf pc. SUC(SUC(LENGTH ys)) < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ordered_mc /\ read RIP s = word pc /\
          read RDI s = buf /\ read RSI s = word(SUC(SUC(LENGTH ys))) /\
          ht_ord_data (CONS x (CONS y ys)) buf s)
     (\s. if ht_earlier (ht_text x) (ht_text y)
          then bytes_loaded s (word pc) ht_ordered_mc /\ read RIP s = word pc /\
               read RDI s = word_add buf (word 16) /\ read RSI s = word(SUC(LENGTH ys)) /\
               ht_ord_data (CONS y ys) (word_add buf (word 16)) s
          else read RIP s = word(pc+64)) ht_ord_frame`;;

let ht_ord_frame_keep th =
  ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_ord_frame;ht_chn_regs] th);;

let HT_ORD_STEP = prove
 (ht_ord_step_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_ORD_PAIR) THEN
  MP_TAC(SPECL [`pc:num`;`buf:int64`;`a:int64`;`b:int64`;`LENGTH(xs:byte list)`;
    `LENGTH(zs:byte list)`;`LENGTH(ys:string list)`] HT_ORD_HEAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_ord_keep o MATCH_MP HT_ORD_OCTET_KEEP)) THEN
  MP_TAC(SPECL [`xs:byte list`;`zs:byte list`;`pc:num`;`a:int64`;`b:int64`] HT_ORD_CMP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_ord_mem) THEN ASM_REWRITE_TAC ht_ord_mem;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_ord_keep) THEN
  ASM_CASES_TAC `ht_earlier (ht_text x) (ht_text y)` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [ALL_TAC;MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ord_frame;ht_chn_regs]] THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`buf:int64`;`SUC(LENGTH(ys:string list))`] HT_ORD_ADVANCE) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_ord_mem) THEN ASM_REWRITE_TAC ht_ord_mem;ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (ht_ord_frame_keep o MATCH_MP HT_ORD_MOVE_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE ht_ord_mem) THEN ASM_REWRITE_TAC (ht_ord_frame::ht_chn_regs::ht_ord_mem) THEN
  MATCH_MP_TAC HT_ORD_DATA_KEEP THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]);;

let ht_ord_loop_spec =
 `!vs pc buf. LENGTH vs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ordered_mc /\ read RIP s = word pc /\
          read RDI s = buf /\ read RSI s = word(LENGTH vs) /\ ht_ord_data vs buf s)
     (\s. read RIP s = word(pc + (if ht_ordered_names vs then 67 else 64))) ht_ord_frame`;;

let ht_ord_small n =
  MP_TAC(SPECL [`pc:num`;n] HT_ORD_SHORT) THEN ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV;DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[LENGTH];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ht_ord_keep o MATCH_MP HT_ORD_OCTET_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_ordered_names;ALL;ht_ord_frame;ht_chn_regs];;

let HT_ORD_LOOP = prove
 (ht_ord_loop_spec,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
    X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN ht_ord_small `0`;
    FIRST_X_ASSUM (LABEL_TAC "prev")] THEN
  MP_TAC(ISPEC `t:string list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `y:string` (X_CHOOSE_THEN `ys:string list` SUBST_ALL_TAC))) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;LENGTH] THEN DISCH_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THENL [ht_ord_small `SUC 0`;ALL_TAC] THEN
  MP_TAC(SPECL [`h:string`;`y:string`;`ys:string list`;`buf:int64`;`pc:num`] HT_ORD_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ht_ord_frame_keep) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[HT_ORDERED_STEP] THEN STRIP_TAC THENL
   [ALL_TAC;MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "prev" (MP_TAC o SPECL [`pc:num`;`word_add buf (word 16):int64`]) THEN
  ANTS_TAC THENL [REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[LENGTH];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ht_ord_frame_keep) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ord_frame;ht_chn_regs]);;

let ht_ordered_spec =
 `!pc stack ra buf a xs vs. LENGTH vs < 2 EXP 64 /\ LENGTH xs < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ordered_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = buf /\ read RSI s = word(LENGTH vs) /\ ht_ds_rows a xs vs buf s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = if ht_ordered_names vs then word 1 else word 0)
     ht_ord_exit`;;

let HT_ORDERED_MACHINE = prove
 (ht_ordered_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_ORD_LOOP) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_ORD_ROWS THEN
    MAP_EVERY EXISTS_TAC [`a:int64`;`xs:byte list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ht_ord_frame_keep) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`ht_ordered_names vs`] HT_ORD_RETURN) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE ht_ord_mem) THEN ASM_REWRITE_TAC ht_ord_mem;ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ord_exit;ht_chn_regs] o MATCH_MP HT_ORD_RETURN_KEEP)) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ord_exit;ht_chn_regs]);;
