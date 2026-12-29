(* The ordinary checker now runs only after the declaration branch
   has been excluded. Carry the entire extended signature through it,
   including the agreement between its directories and the term DAG. *)
needs "../../proof/typed_ordinary.ml";;
needs "../../proof/outer_inner.ml";;

let ht_td_saved = new_definition
 `ht_td_saved job a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       st k fresh s <=>
    ht_sg_goal (FST layout) ptr ws s /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    read (memory :> bytes64 (word_add (FST layout) (word 400))) s = word k /\
    read (memory :> bytes64 (word_add (FST layout) (word 392))) s = ht_td_flag k fresh /\
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors st s`;;

let ht_td_saved_clear = new_definition
 `ht_td_saved_clear a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes <=>
    ht_sg_clear (FST layout) ptr ws writes /\
    ALL (nonoverlapping (word(pc+25720),147)) writes /\
    ALL (nonoverlapping (word(pc+15185),3578)) writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 400),8)) writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 392),8)) writes /\
    ht_td_extra_clear a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors writes`;;

let HT_TD_SAVED_SAFE = prove
 (`!a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors st k fresh writes.
    ht_td_saved_clear a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors writes ==>
    ht_ev_safe (ht_td_saved job a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
        st k fresh) writes`,
  REWRITE_TAC[ht_ev_safe;ht_td_saved_clear;ht_td_saved] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_SG_KEEP;
    MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_CODE_FRAME;
    MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_TD_EXTRA_KEEP THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`writes:(int64#num)list`] THEN
    ASM_REWRITE_TAC[]] THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[fst HT_OG_EXEC;fst HT_ANCHOR_EXEC]);;

let ht_td_ordinary_space = new_definition
 `ht_td_ordinary_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    let ctx = FST layout in
    let body = word_sub stack (word 24) in
    let sp = word_sub body (word 8) in
    let sp' = word_sub sp (word 16) in
    let clear = ht_td_saved_clear a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors in
    ht_td_pick_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    clear [(word_sub stack (word 32),32)] /\
    clear [(word_sub body (word 16),16)] /\
    clear (ht_qwrites body ctx) /\
    clear (ht_sq_writes sp ctx base cap) /\
    clear (ht_t_writes sp ctx cells ends room limit) /\
    clear (ht_pc_writes sp' pool) /\
    clear (ht_iv_writes sp' base cap) /\
    clear [(ht_visit_area sp,3145728)] /\
    clear (ht_slash_writes sp ctx lb lc lh ids)`;;

let HT_TD_SAVED_EMPTY = prove
 (`!a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors.
    ht_td_saved_clear a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors []`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_td_saved_clear;ht_sg_clear;ht_td_extra_clear;ht_td_fixed_clear;
    ht_xa_safe;ht_td_vector_clear;ht_td_book_clear;ht_known_clear;ht_pins_clear;ALL;
    GSYM ALLPAIRS_MEM;MEM] THEN SIMP_TAC[] THEN
  REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ht_td_vector_clear;ht_sg_clear;ALL]);;

let HT_TD_INNER_SAFE = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors st k fresh.
    ht_td_ordinary_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors ==>
    ht_inner_safe_for F stack layout cells ends room limit pool base cap lb lc lh ids
      (ht_td_saved job a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors st k fresh)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_ordinary_space;ht_inner_safe_for;ht_ev_safe_for;
    LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC HT_TD_SAVED_SAFE THEN ASM_REWRITE_TAC[HT_TD_SAVED_EMPTY]);;

let HT_TD_RUN_EXTRA = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y P u xs st s.
    ht_with_exports (ht_ev_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       (ht_ev_extra P (ht_drive_saved stack ra b x y))) u xs st s <=>
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs st s /\ P s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_ev_save;ht_ev_extra;ht_outer_plain;ht_with_exports;
    ht_ev_run;ht_ev_restrict;LET_DEF;LET_END_DEF;ht_i_state;ht_ready;ht_exports_of] THEN MESON_TAC[]);;

let ht_td_inner_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       st k fresh.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_ordinary_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors ==>
    ht_record_contract ht_export_route F T pc (word_sub stack (word 24)) (FST layout)
      (ht_with_exports (ht_ev_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
        (ht_ev_extra (ht_td_saved job a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors st k fresh)
          (ht_drive_saved stack ra b x y))))
      (ht_ev_extra (ht_td_saved job a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors st k fresh)
          (ht_drive_saved stack ra b x y)) ([],(ht_task_goal job))`;;

let HT_TD_INNER = prove
 (ht_td_inner_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_config] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_INNER_EXPORT THEN
  MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`ptr:int64`;`ws:int16 list`] THEN
  ASM_REWRITE_TAC[HT_SG_EQUIPPED] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_TD_INNER_SAFE THEN EXISTS_TAC `classes:int64` THEN ASM_REWRITE_TAC[];
    SIMP_TAC[ht_td_saved]]);;

let ht_td_regular_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more ds tys tms db labels req fresh.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_ordinary_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_full_live (ht_task_policy job) (ds,tys,tms,db,labels,req) /\
    ht_drive_region u input pc (word_sub stack (word 24)) /\
    ht_take_record input = SOME(c,xs,more) /\ ~ht_declaration_opcode (val c) ==>
    hoare x86
     (\s. ht_export_route u pc (word_sub stack (word 24)) (FST layout) (SOME(c,xs,more)) s /\
          ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
            u input (tys,tms,db,labels,ht_td_pending req) s /\
          ht_td_saved job a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
            (ds,tys,tms,db,labels,req) (val c) fresh s)
     (\t. ht_td_returned pc (word_sub stack (word 24)) (FST layout) (ht_drive_saved stack ra b x y)
            (word_add u (word(2 + LENGTH xs))) more t /\
          ht_td_saved job a bs pc layout ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
            (ds,tys,tms,db,labels,req) (val c) fresh t /\
          (read RAX t = word 0 \/ ?post.
             ht_set_advance (CONS (val c) (MAP val xs)) (tys,tms,db,labels,ht_td_pending req) = SOME post /\
             ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
               (word_add u (word(2 + LENGTH xs))) more post t))`;;

let HT_TD_REGULAR = prove
 (ht_td_regular_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o el 3 o CONJUNCTS o GEN_REWRITE_RULE I [ht_full_live]) THEN
  MP_TAC(SPECL (ht_td_args @ [ht_td_st;`val(c:byte)`;`fresh:int64`]) HT_TD_INNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (MP_TAC o SPECL
    [ht_td_old;`input:byte list`;`u:int64`;`c:byte`;`xs:byte list`;`more:byte list`] o
    last o CONJUNCTS o REWRITE_RULE[ht_record_contract])] THEN
  ASM_REWRITE_TAC[ht_policy_live;ht_term_live;ht_policy_advance;HT_TD_RUN_EXTRA;ht_ev_extra;hoare] THEN
  DISCH_TAC THEN X_GEN_TAC `s:x86state` THEN REWRITE_TAC[HT_TD_SPLIT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun h -> MP_TAC(SPEC `s:x86state` h)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SPEC_TAC (`s:x86state`,`s:x86state`) THEN MATCH_MP_TAC EVENTUALLY_MONO THEN
  X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_td_returned;ht_td_saved] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  EXISTS_TAC (mk_var("st'",type_of ht_td_old)) THEN ASM_REWRITE_TAC[]);;
