(* The payload is a subregion of the original input. *)
needs "../../proof/outer_var.ml";;
needs "../../proof/input_suffix.ml";;

let ht_outer_qplace = new_definition
 `ht_outer_qplace a bs pc layout stack classes <=>
    let entry = (pc+15185)+1328 in
    ht_space layout /\
    ALL (nonoverlapping (word_sub stack (word 216),216))
      [(word entry,LENGTH ht_wrapq_mc);(a,LENGTH(bs:byte list));(classes,512)] /\
    ALLPAIRS nonoverlapping
      [(word entry,LENGTH ht_wrapq_mc);(word_sub stack (word 216),224);
       (a,LENGTH bs);(classes,512)] (ht_regions layout)`;;

let ht_oq_space_spec =
 `!a bs pc layout stack classes u input c xs more.
    ht_outer_qplace a bs pc layout stack classes /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\ LENGTH xs < 2 EXP 64 - 1 ==>
    ht_wrapper_space layout ht_wrapq_mc ((pc+15185)+1328) stack (word_add u (word 1)) xs classes`;;

let HT_OQ_SPACE = prove
 (ht_oq_space_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_qplace;LET_DEF;LET_END_DEF;ht_wrapper_space;ALLPAIRS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN ASM_REWRITE_TAC[ALL] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MP_TAC(SPECL [`a:int64`;`bs:byte list`;`u:int64`;`input:byte list`;`c:byte`;`xs:byte list`;
      `more:byte list`;`[(word_sub stack (word 216):int64,216)]`] HT_OUTER_PAYLOAD) THEN
    ASM_REWRITE_TAC[ALL] THEN DISCH_THEN MATCH_MP_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_OUTER_PAYLOAD THEN
    MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`input:byte list`;`c:byte`;`more:byte list`] THEN
    ASM_REWRITE_TAC[]]);;
