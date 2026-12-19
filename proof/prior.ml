(* In an earlier context, a name already in use cannot be rebound
   by the remaining declarations. Thus it has its final pinned meaning. *)
needs "../proof/interpret_history.ml";;
needs "../proof/fermat_model.ml";;

let ht_refs = new_recursive_definition ht_plain_tm_RECURSION
 `(ht_refs (HVarM n a) = [n]) /\
  (ht_refs (HEqM a) = []) /\
  (ht_refs (HSelM a) = []) /\
  (ht_refs (HAppM f x) = APPEND (ht_refs f) (ht_refs x)) /\
  (ht_refs (HAbsM n a b) = ht_refs b)`;;

let ht_pknown = new_definition
 `ht_pknown es n <=> MEM n (MAP FST (ht_psyms es))`;;

let HT_PKNOWN_TAIL = prove
 (`!es d n. ht_pknown es n ==> ht_pknown (CONS d es) n`,
  REWRITE_TAC[ht_pknown;ht_psyms;MAP_APPEND;MEM_APPEND] THEN MESON_TAC[]);;

let HT_PKNOWN_MORE = prove
 (`!more es n. ht_pknown es n ==> ht_pknown (APPEND more es) n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND] THEN ASM_MESON_TAC[HT_PKNOWN_TAIL]);;

let HT_PKNOWN_TERM = prove
 (`!es t. ht_plain_language (ht_parity es) (ht_psymbol es) t ==>
    !n. MEM (ht_const n) (ht_refs t) ==> ht_pknown es n`,
  GEN_TAC THEN MATCH_MP_TAC ht_plain_tm_INDUCT THEN
  REWRITE_TAC[ht_refs;ht_plain_language;MEM;MEM_APPEND] THEN
  SUBGOAL_THEN `!n a. ht_psymbol es n a ==> ht_pknown es n` ASSUME_TAC THENL
   [REWRITE_TAC[ht_pknown;ht_psymbol;MEM_MAP;EXISTS_PAIR_THM;FST] THEN MESON_TAC[];
    ASM_MESON_TAC[HT_NAMESPACES]]);;

let HT_PKNOWN_BODY = prove
 (`!axioms es n b t. ht_ptheory axioms es /\ MEM (HPDefine n b t) es ==>
    !m. MEM (ht_const m) (ht_refs t) ==> ht_pknown es m`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;ht_ptheory] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
    (DISJ_CASES_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC)) THENL
   [REWRITE_TAC[ht_pupdate;ht_pgood;ht_plain_good] THEN MESON_TAC[HT_PKNOWN_TAIL;HT_PKNOWN_TERM];
    ASM_MESON_TAC[HT_PKNOWN_TAIL]]);;

let HT_EARLIER_THEORY = prove
 (`!axioms more es. ht_ptheory axioms (APPEND more es) ==> ht_ptheory axioms es`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;ht_ptheory] THEN ASM_MESON_TAC[]);;

let HT_PKNOWN_DEFINITION = prove
 (`!axioms more es n b t. ht_ptheory axioms (APPEND more es) /\
      MEM (HPDefine n b t) (APPEND more es) /\ ht_pknown es n ==>
      MEM (HPDefine n b t) es`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;ht_ptheory;MEM] THENL [MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
    (CONJUNCTS_THEN2 (DISJ_CASES_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) ASSUME_TAC)) THENL
   [REWRITE_TAC[ht_pupdate;ht_psym_fresh;GSYM ht_pknown] THEN ASM_MESON_TAC[HT_PKNOWN_MORE];
    ASM_MESON_TAC[]]);;

let ht_ppinned = new_definition
 `ht_ppinned es <=>
    ht_ptheory (set_of_list ht_pflt_axioms) es /\
    !n b t. MEM (HPDefine n b t) ht_pflt_plan /\ ht_pknown es n ==>
            MEM (HPDefine n b t) es`;;

let HT_PPREFIX = prove
 (`!more es. ht_pflt_result (APPEND more es) ==> ht_ppinned es`,
  REWRITE_TAC[ht_pflt_result;ht_ppinned] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[HT_EARLIER_THEORY];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC (SPECL
     [`set_of_list ht_pflt_axioms`;`more:ht_plain_entry list`] HT_PKNOWN_DEFINITION) THEN
    ASM_SIMP_TAC[]]);;

let HT_PPIN_STEP = prove
 (`!es n b t. ht_ppinned es ==> MEM (HPDefine n b t) ht_pflt_plan ==>
    ht_pknown es n ==>
    MEM (HPDefine n b t) es /\
    (!m. MEM (ht_const m) (ht_refs t) ==> ht_pknown es m)`,
  REWRITE_TAC[ht_ppinned] THEN MESON_TAC[HT_PKNOWN_BODY]);;

(* Only the three axiom syntax trees and the independently written
   pin list are read here. Every dependency edge and membership test
   below is proved by evaluation in HOL Light. *)
let ht_pin_entry name =
  find (fun d -> let head,args = strip_comb d in
    head = `HPDefine` && hd args = mk_string name)
    (dest_list(rhs(concl ht_pflt_plan)));;

let [ht_eta_statement;ht_choice_statement;ht_inf_statement] =
  dest_list(rhs(concl ht_pflt_axioms));;

let ht_pin_chain tm edges =
  let es = `es:ht_plain_entry list` in
  let hyp = mk_conj(mk_comb(`ht_ppinned`,es),
    list_mk_comb(`ht_pgood`,[es;tm;`HBoolT`])) in
  let hp,hg = CONJ_PAIR(ASSUME hyp) in
  let h0 = MATCH_MP (SPEC es HT_PKNOWN_TERM)
    (CONJUNCT1(REWRITE_RULE[ht_pgood;ht_plain_good] hg)) in
  let edge acc (name,parent) =
    let d = ht_pin_entry name in
    let n,b,t = match snd(strip_comb d) with [n;b;t] -> n,b,t | _ -> failwith "pin" in
    let path = SPEC n (if parent="" then h0 else CONJUNCT2 (assoc parent acc)) in
    let found = MP path (prove(lhand(concl path),REWRITE_TAC[ht_const;HD;ht_refs;MEM;APPEND])) in
    let pin = MP (SPECL [es;n;b;t] HT_PPIN_STEP) hp in
    let member = prove(lhand(concl pin),REWRITE_TAC[ht_pflt_plan;MEM]) in
    (name,MP (MP pin member) found)::acc in
  let pins = itlist (C edge) (rev edges) [] in
  GEN es (DISCH hyp (end_itlist CONJ (map (CONJUNCT1 o snd) (rev pins))));;

let HT_ETA_PINS = ht_pin_chain ht_eta_statement ["!","";"T","!"];;
let HT_CHOICE_PINS = ht_pin_chain ht_choice_statement
  ["!","";"T","!";"==>","";"/\\","==>"];;
let HT_INFINITY_PINS = ht_pin_chain ht_inf_statement
  ["?","";"/\\","";"~","";"ONE_ONE","";"ONTO","";"!","?";
   "T","!";"==>","?";"F","~"];;
