(* The only remaining record obligations are definition introduction
   and the matching t claim. Both qualified declaration paths are
   covered by concrete code under the stated memory layout. *)
needs "../../proof/outer_defined.ml";;

let ht_outer_declarations = new_definition
 `ht_outer_declarations a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal <=>
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_access pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_outer_changes (FST layout)) /\
    ht_outer_qplace a bs pc layout (word_sub (word_sub stack (word 24)) (word 8)) classes /\
    ht_outer_slot_place a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc
      (ht_writable layout (word_sub (word_sub stack (word 24)) (word 8))) /\
    ht_outer_c_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc`;;

let ht_outer_def_cases = new_definition
 `ht_outer_def_cases a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal <=>
    !u input c xs more env rest fresh tys tms db ns pending s.
      ht_outer_suffix a bs u input /\
      (val c = 67 \/ val c = 116 /\ fresh) /\
      ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s ==>
      eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) s`;;

let ht_outer_reduce_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal.
    ht_outer_declarations a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_def_cases a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal ==>
    ht_outer_cases a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal`;;

let HT_OUTER_REDUCE = prove
 (ht_outer_reduce_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_declarations;ht_outer_cases;ht_outer_special] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "defs" o REWRITE_RULE[ht_outer_def_cases])) THEN
  let fields = ht_outer_row @ [`env:(string#term)list`;`rest:(string#term option)list`;`fresh:bool`] @
     striplist dest_pair ht_outer_st @ [`s:x86state`] in
  MAP_EVERY X_GEN_TAC fields THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC)) ASSUME_TAC)) THENL
   [MATCH_MP_TAC (SPECL (ht_outer_args @ fields) HT_OUTER_D);
    MATCH_MP_TAC (SPECL (ht_outer_args @ fields) HT_OUTER_C);
    USE_THEN "defs" (MATCH_MP_TAC o SPECL fields)] THEN ASM_REWRITE_TAC[]);;

let HT_OUTER_DECLARATIONS = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal.
    ht_outer_xcase a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole /\
    ht_outer_declarations a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_def_cases a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal ==>
    hoare x86
     (ht_outer_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc)
     (\s. ht_drive_return stack ra b x y (read RAX s) s /\
       (read RAX s = word 0 \/
        read RAX s = word 1 /\ ?env. ALL2 ht_fp_fits whole env /\
        ht_ax_check (ht_xa_allow axs) (MAP val bs) = SOME(env,[],goal) /\
        ht_history env /\ ht_from (ht_xa_allow axs) env [] goal))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN (fun h ->
    ASSUME_TAC(MATCH_MP HT_OUTER_REDUCE h) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_declarations] (CONJUNCT1 h))) THEN
  MATCH_MP_TAC(SPECL ht_outer_args HT_OUTER_CHECKED) THEN ASM_REWRITE_TAC[]);;
