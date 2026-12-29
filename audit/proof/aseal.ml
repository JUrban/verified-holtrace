(* The parameter vector supplies the variable set. A subset predicate
   may use variables that do not occur in its type. *)
needs "../../proof/seal_return.ml";;
needs "../../proof/type_context.ml";;

let HT_AS_VARIABLES = prove
 (`!k vs. ht_tyvars (ht_tyapp k (MAP Tyvar vs)) = vs`,
  GEN_TAC THEN REWRITE_TAC[ht_tyapp;ht_tyvars;HT_STAMP_RIGID;APPEND] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;ht_tyargs;ht_tyvars;APPEND]);;

let HT_ASEAL_MACHINE =
  let vs,_ = strip_forall(concl HT_SEAL_ANY) in
  GENL (butlast(subtract vs [`scheme:type`]) @ [`k:num`;`vs:string list`;`ra:int64`])
    (REWRITE_RULE[HT_AS_VARIABLES;HT_SEALED_RHS]
       (INST [`ht_tyapp k (MAP Tyvar vs)`,`scheme:type`] (SPEC_ALL HT_SEAL_ANY)));;

let HT_AS_DECLARE = prove
 (`!ds name k a r vs p ty.
    ht_operator_fresh ds name k /\ ht_symbol_fresh ds a /\ ht_symbol_fresh ds r /\
    ~(a = r) /\ ht_ordered_names vs /\ ALL (\x. MEM x (ht_tmvars p)) vs /\
    ht_in_language ds p /\ ht_wt p /\ typeof p = Fun ty Bool /\
    ht_closed_rhs p /\ ALL (\x. MEM x vs) (ht_tmvars p)
    ==> ht_can_declare ds (HSubset name k a r vs p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_can_declare;ht_parameters;domain] THEN
  MP_TAC(SPECL [`ds:ht_entry list`;`p:term`] HT_LANGUAGE_TYPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[ht_type_ok_CASES]) THEN
  REWRITE_TAC[ht_tyapp;type_INJ;type_DISTINCT] THEN MESON_TAC[]);;
