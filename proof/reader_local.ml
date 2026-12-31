(* The streaming specification reader reuses the checks made at insertion.
   The public specification still reads every record and checks every proof. *)
needs "../../proof/reader_echo.ml";;

(* The children of an application or abstraction already belong to the
   current language. Check the new type equation or the binder's origin.
   In particular a defined constant has type information but cannot bind. *)
let ht_top = new_recursive_definition term_RECURSION
 `(ht_top ds (Var s ty) <=> ht_in_language ds (Var s ty)) /\
  (ht_top ds (Equal ty) <=> ht_in_language ds (Equal ty)) /\
  (ht_top ds (Select ty) <=> ht_in_language ds (Select ty)) /\
  (ht_top ds (Comb f x) <=> typeof f = Fun (typeof x) (codomain (typeof f))) /\
  (ht_top ds (Abs s ty b) <=> ht_user_var (Var s ty))`;;

let ht_local_term_read = new_recursive_definition list_RECURSION
 `(ht_local_term_read ds tys tms [] = NONE) /\
  (ht_local_term_read ds tys tms (CONS tag args) =
    ht_bind (ht_read_index (LENGTH tys) args) (\q.
      let ty = EL (FST q) tys in
      let rest = SND q in
      ht_bind (if tag = 100 then ht_bind (ht_symbol rest) (\s. SOME(Var (ht_user s) ty))
               else if tag = 99 /\ ~(rest = [61]) /\ ~(rest = [64])
                    then ht_bind (ht_symbol rest) (\s. SOME(Var (ht_const s) ty))
               else ht_candidate tms tag ty rest)
        (\tm. if ht_top ds tm /\ typeof tm = ty then SOME tm else NONE)))`;;

(* Every member of a claim comes from the checked term archive. We must
   still check Boolean type, duplicate hypotheses and the inference itself.
   S and T use the same capture-avoiding comparisons as HT_PROJECTED. *)
let ht_local_match = new_definition
 `ht_local_match (h,p) (k,q) <=>
     ALL (\t. typeof t = Bool) (CONS q k) /\
     ht_unique_hyps k /\ ACONV p q /\
     ALL (\t. EX (ACONV t) k) h /\
     ALL (\u. EX (\t. ACONV t u) h) k`;;

let ht_local_direct = new_definition
 `ht_local_direct r db k q <=>
    ht_bind (ht_eval r db) (\got. SOME(ht_local_match got (k,q))) = SOME T`;;

let ht_local_emit = new_definition
 `ht_local_emit k q hs p <=>
    ALL (\t. typeof t = Bool) (CONS q k) /\
    ht_unique_hyps k /\ p = ht_localize q [] /\
    ALL (\x. MEM x (ht_local_list k)) hs /\ ALL (\x. MEM x hs) (ht_local_list k)`;;

let ht_local_step = new_recursive_definition ht_rule_RECURSION
 `(ht_local_step (HRefl t) = ht_local_direct (HRefl t)) /\
  (ht_local_step (HAssume t) = ht_local_direct (HAssume t)) /\
  (ht_local_step (HBeta t) = ht_local_direct (HBeta t)) /\
  (ht_local_step (HTrans i j) = ht_local_direct (HTrans i j)) /\
  (ht_local_step (HComb i j) = ht_local_direct (HComb i j)) /\
  (ht_local_step (HAbs t i) = ht_local_direct (HAbs t i)) /\
  (ht_local_step (HEqmp i j) = ht_local_direct (HEqmp i j)) /\
  (ht_local_step (HDeduct i j) = ht_local_direct (HDeduct i j)) /\
  (ht_local_step (HInst i sub) = \db k q.
     ?a l. ht_get db i a l /\ ALL (\p. ht_replacement (SND p) (FST p)) sub /\
       ht_local_emit k q (MAP (ht_lreplace (ht_limage sub)) (ht_local_list a))
          (ht_lreplace (ht_limage sub) (ht_localize l []))) /\
  (ht_local_step (HType i tys) = \db k q.
     ?a l. ht_get db i a l /\ ALL (\p. ht_typevar (SND p)) tys /\
       ht_local_emit k q (MAP (ht_linst tys) (ht_local_list a))
          (ht_linst tys (ht_localize l [])))`;;

let ht_local_claim = new_recursive_definition ht_request_RECURSION
 `(ht_local_claim policy ds db HIdle k q <=> F) /\
  (ht_local_claim policy ds db (HOrdinary r) k q <=> ht_local_step r db k q) /\
  (ht_local_claim policy ds db (HIntroduce d p) k q <=>
       MEM d ds /\ MEM p (ht_entry_facts d) /\ ht_local_match ([],p) (k,q)) /\
  (ht_local_claim policy ds db (HPostulate p) k q <=>
       policy p /\ k = [] /\ q = p /\ typeof q = Bool)`;;

(* Same transitions as ht_block_record except at term insertion, claim
   matching and rule admission. Check the restriction on names as soon
   as the rule is read. The pending-rule invariant carries it to the claim. *)
let ht_local_record = new_definition
 `ht_local_record policy line (ds,tys,tms,db,(names:(num list)list),req) =
    if line = [] then NONE
    else if ht_kind line = 1 then
      ht_bind (ht_full_type ds (ht_unblock tys) line) (\ty.
        if ht_type_ok (ht_arity ds) ty then SOME(ds,ht_push_slot ty tys,tms,db,names,req) else NONE)
    else if ht_kind line = 2 then
      ht_bind (ht_local_term_read ds (ht_unblock tys) (ht_unblock tms) line) (\tm.
        SOME(ds,tys,ht_push_slot tm tms,db,names,req))
    else if ht_kind line = 3 then
      ht_bind (ht_read_claim (ht_unblock tms) line) (\hp.
        if ht_local_claim policy ds (ht_unblock db) req (FST hp) (SND hp)
        then SOME(ds,tys,tms,ht_push_slot hp db,names,HIdle) else NONE)
    else if ht_kind line = 4 then
      ht_bind (ht_read_name (LENGTH (ht_unblock db)) names line)
        (\name. SOME(ds,tys,tms,db,CONS name names,req))
    else if ~ht_full_replaceable req then NONE
    else if HD line = 67 then
      ht_bind (ht_full_define (ht_unblock tms) (TL line)) (ht_full_install ds tys tms db names)
    else if HD line = 65 then
      ht_bind (ht_full_subset ds (ht_unblock tys) (ht_unblock tms) (LENGTH (ht_unblock db)) (TL line)) (\q.
        if ht_subset_test ds (ht_unblock db) (SND q) (FST q)
        then ht_full_install ds tys tms db names (FST q) else NONE)
    else if HD line = 68 then
      ht_bind (ht_full_companion ds (TL line)) (\d.
        SOME(ds,tys,tms,db,names,HIntroduce d (HD (TL (ht_entry_facts d)))))
    else if HD line = 88 then
      ht_bind (ht_full_axiom (ht_unblock tms) (TL line)) (\p.
        if policy p then SOME(ds,tys,tms,db,names,HPostulate p) else NONE)
    else ht_bind (ht_read_inference (ht_unblock tys) (ht_unblock tms) (LENGTH (ht_unblock db)) line)
        (\r. if ht_named_permitted r then SOME(ds,tys,tms,db,names,HOrdinary r) else NONE)`;;

let ht_local_ask = new_definition
 `ht_local_ask line (ds,tys,tms,db,names,req) =
    if HD line = 88 then
      ht_bind (ht_full_axiom (ht_unblock tms) (TL line))
        (\p. SOME(if ht_flt_policy p then [] else [p]))
    else SOME []`;;

let ht_local_end = new_definition
 `ht_local_end (ds,tys,tms,db,names,req) =
    if ht_unpublish req = HIdle then SOME(ds,[]:term list) else NONE`;;

let ht_local_fold = new_recursive_definition list_RECURSION
 `(ht_local_fold [] st = ht_local_end st) /\
  (ht_local_fold (CONS line lines) st =
      ht_bind (ht_local_record (\p. T) line (ht_before_record line st)) (\st'.
      ht_bind (ht_local_ask line st) (\xs.
      ht_bind (ht_local_fold lines st') (\gs.
        SOME(FST gs,APPEND xs (SND gs))))))`;;

(* Bounds on every index, including both sides of substitution pairs. *)
let HT_READER_ELEMENTS = prove
 (`!tms P. ALL P (tms:A list) ==>
    !ids xs ys. ht_indices (LENGTH tms) ids xs ys ==>
                ALL P (MAP (\i. EL i tms) ids)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_EL] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP HT_INDICES) THEN
  REWRITE_TAC[GSYM ALL_EL;LENGTH_MAP] THEN ASM_SIMP_TAC[EL_MAP]);;

let HT_READER_PAIR = prove
 (`!tms P. ALL P (tms:A list) ==>
     !i j xs ys. ht_indices (LENGTH tms) [i;j] xs ys
              ==> P (EL i tms) /\ P (EL j tms)`,
  REWRITE_TAC[GSYM ALL_EL] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP HT_INDICES) THEN SIMP_TAC[ALL]);;

let HT_READER_CLAIM_TERMS = prove
 (`!tms P line h p. ALL P tms /\ ht_read_claim tms line = SOME(h,p)
      ==> ALL P (CONS p h)`,
  REWRITE_TAC[HT_READ_CLAIM;ht_claim] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HT_READER_ELEMENTS) THEN
  DISCH_THEN(MP_TAC o SPECL [`ids:num list`;`args:num list`;`[]:num list`]) THEN
  ASM_REWRITE_TAC[ALL_APPEND;ALL] THEN MESON_TAC[]);;

let HT_READER_VAR = prove
 (`!s ty. ht_user_var (Var s ty) <=> ?x. s = ht_user x`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_user_var;ht_var;ht_bind;FST;option_INJ;ht_user;HD;
              NOT_CONS_NIL;CONS_11] THEN MESON_TAC[]);;

let HT_READER_NODE = prove
 (`!ds tms tag xs tm.
    ALL ht_wt tms /\ ALL (ht_in_language ds) tms /\
    ht_read_node tms tag xs = SOME tm ==>
    (ht_top ds tm <=> ht_wt tm /\ ht_in_language ds tm)`,
  REWRITE_TAC[HT_NODE] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP HT_READER_PAIR)
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP HT_READER_PAIR)
    (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)))) THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`;`j:num`;`xs:num list`;`[]:num list`]) THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o SPECL
     [`i:num`;`j:num`;`xs:num list`;`[]:num list`]) THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[ht_wt;ht_top;ht_in_language;HT_READER_VAR] THEN MESON_TAC[]);;

let HT_READER_CANDIDATE = prove
 (`!ds tms tag ty xs tm.
    ALL ht_wt tms /\ ALL (ht_in_language ds) tms /\
    ht_candidate tms tag ty xs = SOME tm ==>
    (ht_top ds tm <=> ht_wt tm /\ ht_in_language ds tm)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_candidate] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THENL
   [REWRITE_TAC[ht_read_const] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    REWRITE_TAC[option_INJ;option_DISTINCT] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN REWRITE_TAC[ht_wt;ht_top];
    REWRITE_TAC[HT_BIND;option_INJ] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN REWRITE_TAC[ht_wt;ht_top];
    MESON_TAC[HT_READER_NODE]]);;

let HT_READER_GUARD = prove
 (`!v P t. ht_bind v (\x:A. if P x then SOME x else NONE) = SOME t <=>
           v = SOME t /\ P t`,
  REWRITE_TAC[HT_BIND;HT_OPTION_GUARD;option_INJ] THEN MESON_TAC[]);;

let HT_READER_TERM_READ = prove
 (`!ds tys tms line tm.
    ALL ht_wt tms /\ ALL (ht_in_language ds) tms ==>
    (ht_local_term_read ds tys tms line = SOME tm <=>
     ht_full_term tys tms line = SOME tm /\ ht_wt tm /\ ht_in_language ds tm)`,
  REPLICATE_TAC 3 GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_local_term_read;ht_full_term;option_DISTINCT;LET_DEF;LET_END_DEF;
              ht_full_node;ht_typed_node] THEN
  GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV) [HT_BIND] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [HT_BIND] THEN
  REWRITE_TAC[HT_READER_GUARD;LEFT_AND_EXISTS_THM] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[HT_READER_GUARD]) THENL
   [REWRITE_TAC[HT_BIND;option_INJ] THEN MESON_TAC[ht_top;ht_wt];
    REWRITE_TAC[HT_BIND;option_INJ] THEN MESON_TAC[ht_top;ht_wt];
    ASM_MESON_TAC[HT_READER_CANDIDATE]]);;

let HT_READER_BOOL = prove
 (`!l. ALL (\t. ht_wt t /\ typeof t = Bool) l <=>
       ALL ht_wt l /\ ALL (\t. typeof t = Bool) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL] THEN ITAUT_TAC);;

let HT_READER_MATCH = prove
 (`!k q got. ALL ht_wt (CONS q k) ==>
      (ht_matches got (k,q) <=> ht_local_match got (k,q))`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_matches;ht_local_match;HT_READER_BOOL] THEN SIMP_TAC[]);;

let HT_READER_DIRECT = prove
 (`!k q r db. ALL ht_wt (CONS q k) ==>
      (ht_set_step r db (k,q) <=> ht_local_direct r db k q)`,
  SIMP_TAC[ht_set_step;ht_local_direct;HT_BIND;HT_READER_MATCH]);;

let HT_READER_STEP = prove
 (`!r db k q. ALL ht_wt (CONS q k) ==>
      (ht_set_step r db (k,q) <=> ht_local_step r db k q)`,
  MATCH_MP_TAC ht_rule_INDUCT THEN
  REWRITE_TAC([ht_local_step;ht_local_emit;HT_REQUEST_GET;HT_READER_BOOL] @
              ht_request_substitutions) THEN SIMP_TAC[HT_READER_DIRECT]);;

let ht_pending_ok = new_recursive_definition ht_request_RECURSION
 `(ht_pending_ok ds HIdle <=> T) /\
  (ht_pending_ok ds (HOrdinary r) <=> ht_admissible ds r) /\
  (ht_pending_ok ds (HIntroduce d p) <=> T) /\
  (ht_pending_ok ds (HPostulate p) <=> T)`;;

let HT_READER_CLAIM = prove
 (`!req policy ds db k q. ht_pending_ok ds req /\ ALL ht_wt (CONS q k)
    ==> (ht_full_claim policy ds db req k q <=> ht_local_claim policy ds db req k q)`,
  MATCH_MP_TAC ht_request_INDUCT THEN
  REWRITE_TAC[ht_pending_ok;ht_full_claim;ht_local_claim] THEN
  SIMP_TAC[HT_READER_MATCH;HT_READER_STEP] THEN REWRITE_TAC[ALL] THEN MESON_TAC[]);;

let HT_READER_PAIRS = prove
 (`!tms P. ALL P (tms:A list) ==>
    !ps xs. ht_pairs tms ps xs ==>
      ALL (\p. P(FST p)) ps /\ ALL (\p. P(SND p)) ps`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP HT_READER_PAIR) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_pairs;ALL] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[FST;SND] THEN ASM_MESON_TAC[]);;

let HT_READER_INFERENCE = prove
 (`!ds tys tms n line r.
    ALL (ht_type_ok (ht_arity ds)) tys /\ ALL (ht_in_language ds) tms /\
    ht_read_inference tys tms n line = SOME r
    ==> (ht_admissible ds r <=> ht_named_permitted r)`,
  REWRITE_TAC[HT_READ_INFERENCE;ht_inference;ht_admissible] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP HT_READER_PAIRS)
    (CONJUNCTS_THEN2 (fun th -> ASSUME_TAC(MATCH_MP HT_READER_PAIRS th) THEN
      ASSUME_TAC(REWRITE_RULE[GSYM ALL_EL] th)) STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ht_legal_types;ht_arguments;distinctness "ht_rule";injectivity "ht_rule";
                  ALL;ALL_APPEND;ALL_MAP;o_DEF] THEN
  RULE_ASSUM_TAC (fun th -> try REWRITE_RULE[ALL] (MATCH_MP HT_INDICES th)
                            with Failure _ -> try MATCH_MP HT_INDEX th with Failure _ -> th) THEN
  ASM_MESON_TAC[]);;

let HT_READER_BIND = prove
 (`!v f g. (!x:A. v = SOME x ==> f x = g x)
    ==> ht_bind v f = (ht_bind v g:B option)`,
  MATCH_MP_TAC option_INDUCT THEN SIMP_TAC[ht_bind;option_INJ]);;

let HT_READER_OPTION = prove
 (`!a b:A option. (!x. a = SOME x <=> b = SOME x) ==> a = b`,
  MATCH_MP_TAC option_INDUCT THEN
  CONJ_TAC THENL [ALL_TAC;GEN_TAC] THEN MATCH_MP_TAC option_INDUCT THEN
  SIMP_TAC[option_DISTINCT;option_INJ] THEN MESON_TAC[]);;

let HT_READER_TERM_CONT = prove
 (`!ds tys tms line f.
    ALL ht_wt tms /\ ALL (ht_in_language ds) tms ==>
    ht_bind (ht_local_term_read ds tys tms line) f =
    ht_bind (ht_full_term tys tms line)
      (\t. if ht_wt t /\ ht_in_language ds t then (f t:A option) else NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ht_local_term_read ds tys tms line =
    ht_bind (ht_full_term tys tms line)
     (\t. if ht_wt t /\ ht_in_language ds t then SOME t else NONE)`
   SUBST1_TAC THENL
   [MATCH_MP_TAC HT_READER_OPTION THEN
    ASM_SIMP_TAC[HT_READER_TERM_READ;HT_READER_GUARD];
    REWRITE_TAC[HT_BIND_ASSOC;HT_BIND_BRANCH;ht_bind]]);;

(* ht_full_live supplies the two facts about every term, and is preserved
   even when a declaration extends the language between records. *)
let ht_local_live = new_definition
 `ht_local_live policy (ds,tys,tms,db,names,req) <=>
    ht_full_live policy (ht_flat_state (ds,tys,tms,db,names,req)) /\
    ht_pending_ok ds req`;;

let HT_READER_RECORD = prove
 (`!policy line st. ht_local_live policy st ==>
    ht_local_record policy line st = ht_block_record policy line st`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_local_live;ht_flat_state;ht_full_live] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ht_local_record;ht_block_record;HT_READER_TERM_CONT] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC HT_READER_BIND THENL
   [REWRITE_TAC[FORALL_PAIR_THM;FST;SND] THEN REPEAT GEN_TAC THEN DISCH_THEN
      (fun th -> REPEAT (FIRST_X_ASSUM (fun h ->
        ASSUME_TAC(MATCH_MP HT_READER_CLAIM_TERMS (CONJ h th))))) THEN
    ASM_SIMP_TAC[HT_READER_CLAIM];
    GEN_TAC THEN DISCH_THEN (fun th ->
      FIRST_ASSUM (fun a -> FIRST_ASSUM (fun b ->
        ASSUME_TAC(MATCH_MP HT_READER_INFERENCE (CONJ a (CONJ b th)))))) THEN
    ASM_REWRITE_TAC[]]);;

let HT_READER_BEFORE = prove
 (`!line st policy. ht_local_live policy st ==>
    ht_local_live policy (ht_before_record line st)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_local_live;ht_flat_state;ht_full_live;
              ht_before_record] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (prove
   (`!req ds. ht_pending_ok ds req ==> ht_pending_ok ds (ht_unpublish req)`,
    MATCH_MP_TAC ht_request_INDUCT THEN REWRITE_TAC[ht_pending_ok;ht_unpublish])) THEN
  ASM_REWRITE_TAC[]);;

let ht_pending_state = new_definition
 `ht_pending_state (ds,tys,tms,db,names,req) <=> ht_pending_ok ds req`;;

let HT_READER_PENDING = prove
 (`!policy line st st'. ht_pending_state st /\
    ht_block_record policy line st = SOME st' ==> ht_pending_state st'`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[ht_pending_state;ht_block_record;ht_full_install] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[HT_BIND;ht_full_install;HT_OPTION_GUARD;option_INJ;option_DISTINCT;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM (fun th ->
    if is_eq(concl th) && is_var(rhs(concl th)) then SUBST_ALL_TAC(SYM th)
    else failwith "not a variable on the right")) THEN
  ASM_REWRITE_TAC[ht_pending_ok]);;

let HT_READER_LIVE = prove
 (`!policy line st st'. ht_local_live policy st /\
    ht_block_record policy line st = SOME st' ==> ht_local_live policy st'`,
  SUBGOAL_THEN `!policy st. ht_local_live policy st <=>
     ht_full_live policy (ht_flat_state st) /\ ht_pending_state st`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_local_live;ht_pending_state];ALL_TAC] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC HT_FULL_RECORD THEN
    MAP_EVERY EXISTS_TAC [`line:num list`;`ht_flat_state st`] THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM (prove
     (`!m:A option. ht_bind m SOME = m`,
      MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[ht_bind]))] THEN
    ASM_REWRITE_TAC[HT_BLOCK_RECORD;ht_bind];
    ASM_MESON_TAC[HT_READER_PENDING]]);;

let HT_READER_FOLD = prove
 (`!ls st. ht_local_live (\p. T) st ==>
    ht_local_fold ls st = ht_block_fold ls st`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_local_fold;ht_local_end;HT_BLOCK_END];ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ht_local_fold;ht_local_ask;HT_BLOCK_STEP;HT_READER_RECORD;
               HT_READER_BEFORE] THEN
  MATCH_MP_TAC HT_READER_BIND THEN GEN_TAC THEN DISCH_TAC THEN
  BETA_TAC THEN SUBGOAL_THEN `ht_local_live (\p. T) x` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_READER_LIVE;HT_READER_BEFORE]; ASM_SIMP_TAC[]]);;

let HT_READER_LOCAL = prove
 (`!gs. ht_read_spec gs =
    ht_bind (ht_read_lines gs)
      (\ls. ht_local_fold ls ([],(0,[]),(0,[]),(0,[]),[],HIdle))`,
  SIMP_TAC[HT_BLOCK_READER;HT_READER_FOLD;ht_local_live;ht_flat_state;
           HT_UNBLOCK_EMPTY;ht_full_live;ht_theory;ht_full_db;ht_pending_ok;ALL]);;

(* A successful structural comparison can short-circuit alpha comparison.
   Both checks see the actual terms. *)
let HT_READER_ALPHA = prove
 (`!t u. ACONV t u <=> t = u \/ RACONV [] (t,u)`,
  REWRITE_TAC[GSYM ACONV] THEN MESON_TAC[ACONV_REFL]);;

(* Specialize the ten equations to the full argument list expected by
   the proof-producing assembler, including the two substitution rules. *)
let ht_local_rules =
  let instances = map (fun th ->
    let args = [`db:(term list#term)list`;`k:term list`;`q:term`] in
    let eq = itlist (fun a f th -> f (AP_THM th a)) args I th in
    CONV_RULE (RAND_CONV (REWRITE_CONV[ht_local_direct;HT_REQUEST_GET])) eq)
    (CONJUNCTS (SPEC_ALL ht_local_step)) in
  (SPEC_ALL HT_READER_LOCAL) :: instances @ flat(map (CONJUNCTS o SPEC_ALL)
    [ht_top;ht_local_term_read;ht_local_match;ht_local_emit;ht_local_claim;
     ht_local_record;ht_local_fold;ht_local_ask;ht_local_end;HT_READER_ALPHA]);;
