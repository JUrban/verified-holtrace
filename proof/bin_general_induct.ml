(* The induction is on the pattern. A replacement can have arbitrary
   shape and may be larger than the term being instantiated. *)
needs "../../proof/bin_general_descend.ml";;

let HT_GG_PAIRED = prove
 (`!bits active g b env i j live var path.
    ht_alpha_env g var path env /\ ht_seek_ids live g var /\
    live i /\ live j /\ val i < 134217728 /\ val j < 134217728 /\
    ht_gg_hit path i j ==> ht_gg_match bits active g b env (g i) (g j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (MP_TAC o SPECL [`i:int32`;`j:int32`] o MATCH_MP HT_GG_HIT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ht_seek_ids];ALL_TAC] THEN
  REWRITE_TAC[ht_gg_bound] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_GG_BOUND THEN ASM_REWRITE_TAC[]);;

let HT_GG_WALK = prove
 (`!pc nodes nt work J D bits active live g var table.
    (!c. ht_gg_context pc nodes nt work (D c)) /\
    (!c s. D c s ==> J s) /\ ht_seek_ids live g var /\
    (!k. live k ==> val k < 134217728) /\
    (!c. ht_alpha_rows nodes nt bits live g var table (D c)) /\
    ht_gg_service pc J D work bits active live g var
    ==> !p i. live i /\ g i = p ==> ht_gg_walk pc J D work bits active var live g i p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_SEEK_INDUCT THEN
  X_GEN_TAC `p:ht_plain_tm` THEN STRIP_TAC THEN X_GEN_TAC `i:int32` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
  REWRITE_TAC[ht_gg_walk] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun id -> FIRST_ASSUM (ASSUME_TAC o SPEC `b:ht_match_book` o check
    (fun th -> is_forall(concl th) && can (find_term ((=) id)) (concl th))))
    [`ht_gg_context`;`ht_alpha_rows`] THEN
  SUBGOAL_THEN `!t. (D:ht_match_book->x86state->bool) b t /\ read RIP t = word(pc+252)
                   ==> eventually x86 goal t` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ht_alpha_take `i:int32` `u:int32` `x:int32` `tx:int32` `fx:int64` THEN
  SUBGOAL_THEN
   `ht_seek_form live g var (ht_gg_walk pc J D work bits active var live g) i (g i) u x`
   ASSUME_TAC THENL [MATCH_MP_TAC HT_SEEK_FORM_MORE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_alpha_take `j:int32` `v:int32` `y:int32` `ty:int32` `fy:int64` THEN
  SUBGOAL_THEN `val(i:int32) < 134217728 /\ val(j:int32) < 134217728` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[];ALL_TAC] THEN
  ht_alpha_apply HT_GG_BEGIN
    [mk_var("path",ht_alpha_list);`mask:int64`;`i:int32`;`j:int32`;`fx:int64`;
     `s:x86state`;`goal:x86state->bool`] THENL
   [GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `b:ht_match_book`) THEN
    ASM_REWRITE_TAC[HT_MB_EXTENDS] THEN MATCH_MP_TAC HT_GG_SHARED THEN
    MAP_EVERY EXISTS_TAC [`mask:int64`;`fx:int64`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `r:x86state` THEN DISCH_TAC THEN
  ht_alpha_apply HT_GG_ROUTE
    [mk_var("path",ht_alpha_list);`mask:int64`;`i:int32`;`j:int32`;`u:int32`;`v:int32`;
     `r:x86state`;`goal:x86state->bool`] THENL
   [GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `b:ht_match_book`) THEN
    ASM_REWRITE_TAC[HT_MB_EXTENDS] THEN MATCH_MP_TAC HT_GG_PAIRED THEN
    MAP_EVERY EXISTS_TAC [`live:int32->bool`;`var:string->ht_plain_type->int32`;
      mk_var("path",ht_alpha_list)] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
    FIRST_ASSUM (MATCH_MP_TAC o SPECL ([`b:ht_match_book`;`i:int32`;`j:int32`] @ ht_gg_env_args @
        [`t:x86state`;`goal:x86state->bool`]) o REWRITE_RULE[ht_gg_service] o
        check (fun th -> fst(strip_comb(concl th)) = `ht_gg_service`)) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:ht_match_book` THEN GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `c:ht_match_book`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_GG_FREE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_GG_LEFT THEN
    MAP_EVERY EXISTS_TAC [`live:int32->bool`;`var:string->ht_plain_type->int32`;
        mk_var("path",ht_alpha_list)] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_SEEK_FORM_LEAF THEN
    MAP_EVERY EXISTS_TAC [`live:int32->bool`;`g:int32->ht_plain_tm`;
      `\k:int32. \t:ht_plain_tm. T`;`u:int32`;`x:int32`] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
    ht_gg_use HT_GG_DESCEND
     (ht_gg_data @ [`table:int32->ht_plain_type`;`i:int32`;`j:int32`;
       `(g:int32->ht_plain_tm) i`;`(g:int32->ht_plain_tm) j`;`u:int32`;`v:int32`;
       `x:int32`;`y:int32`] @ ht_gg_env_args @
         [`b:ht_match_book`;`t:x86state`;`goal:x86state->bool`])]);;
