(* The successful A branch installs one operator, advances the manifest
   by two rows and leaves the first of its laws pending. *)
needs "../../proof/typed_subset_space.ml";;
needs "../../proof/typed_companion.ml";;

let HT_TD_A_PENDING = prove
 (`!ctx ds n k x y vs pred s.
    read (memory :> bytes64 (word_add ctx (word 392))) s = word 2 ==>
    let d = HSubset n k x y vs pred in
    ht_dr_pending ctx (CONS d ds) (HIntroduce d (HD (ht_entry_facts d))) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;ht_dr_pending] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`0`;`HSubset n k x y vs pred`;`F`] THEN
  ASM_REWRITE_TAC[ht_dr_row;ht_dr_request;FILTER;ht_subset_entry;EL;HD;LENGTH;LT_0]);;

let ht_td_a_change_spec =
 `!a bs layout ind opbase bijbase size root pins pool u input c xs more ds tys tms db labels req
       p q pin rows rs prior old s t writes.
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_td_manifest root pins ds pin rows /\
    ht_td_ranges a bs ind opbase bijbase size ds (word_add p (word 32)) (word_add q (word 64)) rs /\
    (?prev. ht_projection pool prev old s /\ (!i x. prev i x ==> prior i x)) /\
    ALLPAIRS nonoverlapping (ht_projection_regions pool) writes /\ ht_protected writes s t /\
    ht_al_success (FST layout) layout (ht_task_policy job) ds tys tms db labels req prior old rs
        p q pin rows 2 size (word_add u (word 1)) xs t ==>
    ?d next.
      ht_full_record (ht_task_policy job) (CONS 65 (MAP val xs)) (ds,tys,tms,db,labels,req) =
        SOME(CONS d ds,tys,tms,db,labels,next) /\
      ht_td_pending req = NONE /\ ht_td_pending next = NONE /\
      ht_dr_pending (FST layout) (CONS d ds) next t /\
      ht_td_env (CONS d ds) = ht_td_env ds /\
      ht_td_book a bs layout ind opbase bijbase size root pins (CONS d ds) tys tms t /\
      ht_linked pool layout tys tms t`;;

let ht_td_subset = `HSubset name (ht_new_index ds name) absn repn vs pred`;;
let ht_td_a_next = vsubst [ht_td_subset,`d:ht_entry`] `HIntroduce d (HD (ht_entry_facts d))`;;

let HT_TD_A_CHANGE = prove
 (ht_td_a_change_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_al_success;ht_al_done;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [ht_td_subset;ht_td_a_next] THEN
  FIRST_ASSUM (fun h -> ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_TD_REPLACEABLE) h
    |> REWRITE_RULE[ht_kind;HD;ARITH_EQ])) THEN
  ASM_REWRITE_TAC[ht_td_pending;ht_td_env;ht_td_const;APPEND;ht_td_book] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] HT_TD_A_PENDING) THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`p:int64`;`q:int64`;`word_add pin (word 96):int64`;
       mk_var("rest",type_of ht_nm_pins);`more':(int64#num)list`;`types:num->type->bool`;`old:num->term->bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_TD_MANIFEST_A THEN MAP_EVERY EXISTS_TAC
        [ht_al_row;mk_var("g",type_of ht_al_row)] THEN
      FIRST_ASSUM (SUBST_ALL_TAC o check (fun h -> is_eq(concl h) &&
        lhs(concl h) = mk_var("rows",type_of ht_nm_pins))) THEN ASM_REWRITE_TAC[ht_td_names];
      MATCH_MP_TAC HT_TD_RANGES_A THEN MAP_EVERY EXISTS_TAC
        [`rs:(int64#num)list`;`u:int64`;`input:byte list`;`c:byte`;`xs:byte list`;`more:byte list`] THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC HT_TD_RELINK THEN MAP_EVERY EXISTS_TAC
      [`types:num->type->bool`;`old:num->term->bool`;`s:x86state`;`writes:(int64#num)list`] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `prev:num->type->bool` THEN ASM_SIMP_TAC[]]);;

let HT_TD_SAME_SLOTS = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       writes u input c xs more tys tms db labels pending s t.
    ht_outer_slot_clear pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_sg_clear (FST layout) ptr ws writes /\
    ht_protected writes s t /\ ht_take_record input = SOME(c,xs,more) /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws u input (tys,tms,db,labels,pending) s /\
    ht_linked pool layout tys tms t /\
    ht_proof_store (FST layout) cells ends room limit tms db t ==>
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws (word_add u (word(2 + LENGTH xs))) more (tys,tms,db,labels,pending) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_TD_SPLIT;ht_outer_slot_clear;HT_OUTER_VIEW] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun tk ->
    ASSUME_TAC (CONJUNCT1(MATCH_MP HT_OUTER_CURSOR (CONJ h tk))))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `ps:(num#num)list` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_OUTER_BASE_KEEP;MATCH_MP_TAC HT_STASH_MEMORY];
    MATCH_MP_TAC HT_SG_KEEP] THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let ht_td_a_update_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more ds tys tms db labels req p q pin rows rs types old s t writes.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_outer_slot_clear pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_sg_clear (FST layout) ptr ws writes /\
    ht_td_fixed_clear pc (FST layout) root pins axs vr vectors writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 496),16)) writes /\
    ALL (nonoverlapping (symbols,8*SUC nc)) writes /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,ht_td_pending req) s /\
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,tys,tms,db,labels,req) s /\
    ht_td_manifest root pins ds pin rows /\
    ht_td_ranges a bs ind opbase bijbase size ds (word_add p (word 32)) (word_add q (word 64)) rs /\
    (?prev. ht_projection pool prev old s /\ (!i x. prev i x ==> types i x)) /\
    ht_protected writes s t /\
    ht_al_success (FST layout) layout (ht_task_policy job) ds tys tms db labels req types old rs
        p q pin rows 2 size (word_add u (word 1)) xs t /\
    ht_proof_store (FST layout) cells ends room limit tms db t /\
    bytes_loaded t (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded t (word(pc+15185)) ht_opaquegate_mc ==>
    ?st'. ht_td_step (ht_task_policy job) (CONS 65 (MAP val xs)) (ds,tys,tms,db,labels,req) = SOME st' /\
      ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       (word_add u (word(2 + LENGTH xs))) more st' t`;;

let HT_TD_A_UPDATE = prove
 (ht_td_a_update_spec,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  FIRST_ASSUM (ASSUME_TAC o last o CONJUNCTS o GEN_REWRITE_RULE I [ht_outer_slot_clear]) THEN
  let w = `writes:(int64#num)list` in
  MP_TAC(SPECL ((map (fun i -> el i ht_td_args) [0;1;4;23;24;25;26;27;28;10]) @
    ht_td_row @ ht_td_change_args @ [w]) HT_TD_A_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  EXISTS_TAC (vsubst [`CONS (d:ht_entry) ds`,`ds:ht_entry list`;`next:ht_request`,`req:ht_request`] ht_td_st) THEN
  ASM_REWRITE_TAC[ht_td_step;HD;ARITH;ht_bind] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_OUTER_SUFFIX (CONJ h k)))) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `ht_td_pending req = NONE`]) THEN
  MP_TAC(SPECL (ht_td_shared @ [w] @ ht_td_row @
    [`tys:type list`;`tms:term list`;`db:(term list#term)list`;`labels:(num list)list`;
     `NONE:ht_rule option`;`s:x86state`;`t:x86state`]) HT_TD_SAME_SLOTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_extra]) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_LAST_SUBSET) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k -> ASSUME_TAC(MATCH_MP HT_TD_D_STATUS (CONJ h k)))) THEN
  MATCH_MP_TAC HT_TD_REENTER THEN ASM_REWRITE_TAC[ht_td_extra] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_TD_FIXED_KEEP THEN MAP_EVERY EXISTS_TAC [w;`s:x86state`];
    MATCH_MP_TAC HT_TD_REQUIRED_MORE THEN MATCH_MP_TAC HT_TD_REQUIRED_KEEP THEN
    MAP_EVERY EXISTS_TAC [`s:x86state`;w];
    MATCH_MP_TAC HT_OD_PRESERVE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC w] THEN ASM_REWRITE_TAC[]);;
