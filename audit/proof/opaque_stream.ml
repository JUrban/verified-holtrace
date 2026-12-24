(* The result exposes the exact ordered history. Matching a goal alone
   is insufficient when its symbols can be introduced by the input. *)
needs "../proof/opaque_step.ml";;

let ht_opaque_initial = new_definition
 `ht_opaque_initial =
    ([]:(string#term)list,F,[]:type list,[]:term list,[]:(term list#term)list,
     []:(num list)list,NONE:ht_rule option)`;;

let ht_opaque_finish = new_definition
 `ht_opaque_finish (env:(string#term)list,fresh,tys:type list,tms:term list,
                     db:(term list#term)list,names:(num list)list,pending:ht_rule option) =
    if fresh \/ ~(pending = NONE) then NONE
    else ht_bind (ht_lookup db 0) (\hp. SOME(env,hp))`;;

let ht_opaque_fold = new_recursive_definition list_RECURSION
 `(ht_opaque_fold [] st = ht_opaque_finish st) /\
  (ht_opaque_fold (CONS line lines) st =
     ht_bind (ht_opaque_advance line st) (ht_opaque_fold lines))`;;

let ht_opaque_check = new_definition
 `ht_opaque_check bs =
    ht_bind (ht_read_lines bs) (\lines. ht_opaque_fold lines ht_opaque_initial)`;;

let HT_OPAQUE_INITIAL = prove
 (`ht_opaque_live ht_opaque_initial`,
  REWRITE_TAC[ht_opaque_initial;ht_opaque_live;ht_history;ht_established;ALL;option_DISTINCT]);;

let HT_OPAQUE_FINISH = prove
 (`!st env h p. ht_opaque_live st /\ ht_opaque_finish st = SOME(env,h,p)
               ==> ht_proves env h p`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_opaque_live;ht_opaque_finish] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT;HT_BIND;
    EXISTS_PAIR_THM;HT_LOOKUP;option_INJ;PAIR_EQ] THEN
  STRIP_TAC THEN ASM_MESON_TAC[HT_ESTABLISHED_GET]);;

let HT_OPAQUE_FOLD = prove
 (`!ls st env h p. ht_opaque_live st /\ ht_opaque_fold ls st = SOME(env,h,p)
    ==> ht_proves env h p`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_opaque_fold;HT_BIND;HT_OPAQUE_FINISH] THEN
  ASM_MESON_TAC[HT_OPAQUE_ADVANCE]);;

let HT_OPAQUE_SOUND = prove
 (`!bs env h p. ht_opaque_check bs = SOME(env,h,p)
    ==> ht_history env /\ ht_proves env h p /\ ALL (\t. t has_type Bool) (CONS p h)`,
  REWRITE_TAC[ht_opaque_check;HT_BIND] THEN
  MESON_TAC[HT_OPAQUE_INITIAL;HT_OPAQUE_FOLD;HT_PROVES_FORMED]);;

let HT_OPAQUE_PURE = prove
 (`!bs h p. ht_opaque_check bs = SOME([],h,p) ==> ht_derives h p`,
  MESON_TAC[HT_OPAQUE_SOUND;HT_ESTABLISHED_EMPTY]);;
