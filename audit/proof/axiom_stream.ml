(* X and the associated claim must be adjacent and use identical slot
   bytes. The compact stream keeps X only after checking the t record.
   A name, a theorem label or an isolated t cannot authorize a fact. *)
needs "../../proof/opaque_stream.ml";;

let ht_ax_pack = new_recursive_definition list_RECURSION
 `(ht_ax_pack line [] =
     if ~(line = []) /\ HD line = 88 then NONE else SOME [line]) /\
  (ht_ax_pack line (CONS next rest) =
     if ~(line = []) /\ HD line = 88 then
       (if next = CONS 116 (TL line) then SOME (CONS line rest) else NONE)
     else SOME (CONS line (CONS next rest)))`;;

let ht_ax_zip = new_recursive_definition list_RECURSION
 `(ht_ax_zip [] = SOME []) /\
  (ht_ax_zip (CONS line rest) = ht_bind (ht_ax_zip rest) (ht_ax_pack line))`;;

let HT_AX_ORDINARY = prove
 (`!line rest. (line = [] \/ ~(HD line = 88))
    ==> ht_ax_zip (CONS line rest) =
        ht_bind (ht_ax_zip rest) (\ls. SOME(CONS line ls))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ht_ax_zip] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[ht_ax_pack] THEN ASM_MESON_TAC[]);;

let HT_AX_PAIR = prove
 (`!args rest. ht_ax_zip (CONS (CONS 88 args) (CONS (CONS 116 args) rest)) =
     ht_bind (ht_ax_zip rest) (\ls. SOME(CONS (CONS 88 args) ls))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[ht_ax_zip;ht_bind;NOT_CONS_NIL;HD;TL;ht_ax_pack;ARITH] THEN
  MP_TAC(ISPEC `ht_ax_zip rest` (cases "option")) THEN STRIP_TAC THEN ASM_REWRITE_TAC[ht_bind] THEN
  MP_TAC(ISPEC `a:(num list)list` list_CASES) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_ax_pack;ht_bind;HD;TL;ARITH;NOT_CONS_NIL]);;

let ht_ax_publish = new_definition
 `ht_ax_publish allowed args (env:(string#term)list,fresh:bool,tys:type list,tms,
                              db:(term list#term)list,ns:(num list)list,pending:ht_rule option) =
    if pending = NONE then
      ht_bind (ht_read_claim tms (CONS 116 args))
        (\hp. if FST hp = [] /\ allowed (SND hp) /\ ht_wt (SND hp) /\ typeof (SND hp) = Bool
              then SOME(env,F,tys,tms,CONS hp db,ns,NONE:ht_rule option)
              else NONE)
    else NONE`;;

let ht_ax_step = new_definition
 `ht_ax_step allowed line st =
    if ~(line = []) /\ HD line = 88 then ht_ax_publish allowed (TL line) st
    else ht_opaque_advance line st`;;

let HT_AX_PUBLISH = prove
 (`!allowed args st st'. ht_ledger allowed st /\
     ht_ax_publish allowed args st = SOME st' ==> ht_ledger allowed st'`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_ax_publish;HT_OPTION_GUARD;HT_BIND;
    EXISTS_PAIR_THM;option_INJ;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ledger;ht_book] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_ledger`)) THEN
  REWRITE_TAC[ht_ledger;ht_book;ALL;option_DISTINCT] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    MP_TAC(MATCH_MP HT_SCOPE_CLAIM (CONJ h k)))) THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (CONJUNCT1 (SPEC `allowed:term->bool` ht_from_RULES)) THEN ASM_REWRITE_TAC[]);;

let HT_AX_STEP = prove
 (`!allowed line st st'. ht_ledger allowed st /\ ht_ax_step allowed line st = SOME st'
    ==> ht_ledger allowed st'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ax_step] THEN COND_CASES_TAC THEN
  MESON_TAC[HT_AX_PUBLISH;HT_LEDGER_ADVANCE]);;

let ht_ax_fold = new_recursive_definition list_RECURSION
 `(ht_ax_fold allowed [] st = ht_opaque_finish st) /\
  (ht_ax_fold allowed (CONS line lines) st =
     ht_bind (ht_ax_step allowed line st) (ht_ax_fold allowed lines))`;;

let ht_ax_check = new_definition
 `ht_ax_check allowed bs = ht_bind (ht_read_lines bs)
    (\lines. ht_bind (ht_ax_zip lines) (\ls. ht_ax_fold allowed ls ht_opaque_initial))`;;

let HT_AX_INITIAL = prove
 (`!allowed. ht_ledger allowed ht_opaque_initial`,
  REWRITE_TAC[ht_opaque_initial;ht_ledger;ht_book;ht_history;ALL;option_DISTINCT]);;

let HT_AX_FINISH = prove
 (`!allowed st env h p. ht_ledger allowed st /\ ht_opaque_finish st = SOME(env,h,p)
               ==> ht_from allowed env h p`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_ledger;ht_opaque_finish] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT;HT_BIND;
    EXISTS_PAIR_THM;HT_LOOKUP;option_INJ;PAIR_EQ] THEN
  STRIP_TAC THEN ASM_MESON_TAC[HT_BOOK_GET]);;

let HT_AX_FOLD = prove
 (`!allowed ls st env h p. ht_ledger allowed st /\ ht_ax_fold allowed ls st = SOME(env,h,p)
    ==> ht_from allowed env h p`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_ax_fold;HT_BIND;HT_AX_FINISH] THEN
  ASM_MESON_TAC[HT_AX_STEP]);;

let HT_AX_SOUND = prove
 (`!allowed bs env h p. ht_ax_check allowed bs = SOME(env,h,p)
    ==> ht_history env /\ ht_from allowed env h p /\ ALL (\t. t has_type Bool) (CONS p h)`,
  REWRITE_TAC[ht_ax_check;HT_BIND] THEN
  MESON_TAC[HT_AX_INITIAL;HT_AX_FOLD;HT_FROM_FORMED]);;

let HT_AX_BIND_NONE = prove
 (`!v:A option. ht_bind v (\x. NONE:B option) = NONE`,
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[ht_bind]);;

let HT_AX_STEP_NONE = prove
 (`!line st. ht_ax_step (\p. F) line st = ht_opaque_advance line st`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ht_ax_step;HD;TL;NOT_CONS_NIL] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_ax_publish;ht_opaque_advance;ht_kind;ht_read_inference;
    ht_sub_rule;HD;NOT_CONS_NIL;ARITH;HT_AX_BIND_NONE;ht_bind] THEN
  REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]);;

let HT_AX_NO_X = prove
 (`!args st. ht_opaque_advance (CONS 88 args) st = NONE`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_opaque_advance;ht_kind;ht_read_inference;ht_sub_rule;
    HD;NOT_CONS_NIL;ARITH;HT_AX_BIND_NONE;ht_bind;COND_ID]);;

let HT_AX_EMPTY_FOLD = prove
 (`!lines st. ht_bind (ht_ax_zip lines) (\ls. ht_ax_fold (\p. F) ls st) =
              ht_opaque_fold lines st`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_ax_zip;ht_bind;ht_ax_fold;ht_opaque_fold] THEN GEN_TAC THEN
  FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [GSYM (CONV_RULE (RAND_CONV ETA_CONV) (ABS (bndvar(rand(concl th))) (SPEC_ALL th)))]) THEN
  STRUCT_CASES_TAC (ISPEC `ht_ax_zip t` (cases "option")) THEN REWRITE_TAC[ht_bind] THENL
   [STRUCT_CASES_TAC (ISPEC `ht_opaque_advance h st` (cases "option")) THEN REWRITE_TAC[ht_bind];ALL_TAC] THEN
  STRUCT_CASES_TAC (ISPEC `a:(num list)list` list_CASES) THEN REWRITE_TAC[ht_ax_pack] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[ht_bind;ht_ax_fold;HT_AX_STEP_NONE] THEN
  TRY (AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM;ht_ax_fold;HT_AX_STEP_NONE] THEN NO_TAC) THEN
  SUBGOAL_THEN `ht_opaque_advance h st = NONE` (fun th -> REWRITE_TAC[th;ht_bind]) THEN
  SUBGOAL_THEN `h = CONS 88 (TL h)` (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
  REWRITE_TAC[HT_AX_NO_X] THEN FIRST_ASSUM (fun th ->
    MATCH_ACCEPT_TAC (REWRITE_RULE[CONJUNCT2 th] (MATCH_MP CONS_HD_TL (CONJUNCT1 th)))));;

let HT_AX_EMPTY = prove
 (`!bs. ht_ax_check (\p. F) bs = ht_opaque_check bs`,
  REWRITE_TAC[ht_ax_check;HT_AX_EMPTY_FOLD;ht_opaque_check]);;
