(* Dispatch through the graph shape. The two binders may have unrelated
   names, but equality of their stored type indices implies equal types. *)
needs "../../proof/bin_alpha_form.ml";;

let ht_alpha_data =
 [`bits:string->ht_plain_type->num`;`var:string->ht_plain_type->int32`;
  `live:int32->bool`;`g:int32->ht_plain_tm`];;

let ht_alpha_ids = [`l:int32`;`r:int32`;`x:int32`;`y:int32`];;

let ht_alpha_env_args =
 [mk_var("es",ht_alpha_pairs);mk_var("path",ht_alpha_list);`mask:int64`];;

let ht_alpha_take id head arg ty flags =
  FIRST_ASSUM (MP_TAC o SPEC id o REWRITE_RULE[ht_alpha_rows] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_alpha_rows`)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN head (X_CHOOSE_THEN arg
    (X_CHOOSE_THEN ty (X_CHOOSE_THEN flags (CONJUNCTS_THEN2
      (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_node;FORALL_AND_THM;TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`]) STRIP_ASSUME_TAC)))));;

let ht_alpha_apply th args =
  FIRST_ASSUM (fun c -> MATCH_MP_TAC(SPECL args (MATCH_MP th c))) THEN
  REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC;CONJ_TAC]);;

let HT_ALPHA_DESCEND = prove
 (`!pc nodes nt work K.
    ht_alpha_context pc nodes nt work K ==>
    !bits var live g table i j p q u v x y es path mask s goal.
    ht_alpha_rows nodes nt bits live g var table K /\ ht_seek_ids live g var /\
    (!k. live k ==> val k < 134217728) /\ live i /\ live j /\
    ht_seek_form live g var (ht_alpha_walk pc K work bits var live g) i p u x /\
    ht_seek_form live g var (\k t. T) j q v y /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes i 4)) t = x) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes j 4)) t = y) /\
    ht_alpha_env g var path es /\ ht_alpha_mask bits mask es /\
    ~(val u < 1610612736) /\ ht_alpha_agree u v /\ LENGTH path < 134217728 /\
    ht_alpha_branch pc K work path mask i j u v s /\
    (!t. K t /\ read RIP t = word(pc+252) ==> eventually x86 goal t) /\
    (!t. ht_alpha_done pc K work path mask t /\ ht_alpha_eq es p q ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  W (fun (asl,_) -> DISJ_CASES_THEN2
    (X_CHOOSE_THEN `l:int32` (X_CHOOSE_THEN `r:int32` STRIP_ASSUME_TAC))
    (X_CHOOSE_THEN `l:int32` (X_CHOOSE_THEN `r:int32`
     (X_CHOOSE_THEN `n:string` (X_CHOOSE_THEN `m:string`
      (X_CHOOSE_THEN `a:ht_plain_type` (X_CHOOSE_THEN `b:ht_plain_type` STRIP_ASSUME_TAC))))))
    (ht_bin_resolve HT_ALPHA_FORMS asl)) THEN
  MAP_EVERY (fun k -> SUBGOAL_THEN (subst [k,`i:int32`] `val(i:int32) < 134217728`)
     ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC]) ([`i:int32`;`j:int32`] @ ht_alpha_ids) THEN
  MAP_EVERY (fun z -> FIRST_X_ASSUM (SUBST_ALL_TAC o check
    (fun th -> is_eq(concl th) && lhs(concl th) = z)))
   [`p:ht_plain_tm`;`q:ht_plain_tm`;`u:int32`;`v:int32`] THENL
   [ht_alpha_apply HT_ALPHA_SAVE_APP
      ([mk_var("path",ht_alpha_list);`mask:int64`;`i:int32`;`j:int32`] @ ht_alpha_ids @
       [`s:x86state`;`goal:x86state->bool`]) THEN
    X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
    ht_alpha_apply HT_ALPHA_APP_WALK
      (ht_alpha_data @ ht_alpha_ids @ ht_alpha_env_args @ [`t:x86state`;`goal:x86state->bool`]);
    ht_alpha_take `l:int32` `ul:int32` `vl:int32` `tl:int32` `fl:int64` THEN
    ht_alpha_take `r:int32` `ur:int32` `vr:int32` `tr:int32` `fr:int64` THEN
    ht_alpha_apply HT_ALPHA_SAVE_BIND
      ([mk_var("path",ht_alpha_list);`mask:int64`;`i:int32`;`j:int32`] @ ht_alpha_ids @
       [`fl:int64`;`fr:int64`;`tl:int32`;`tr:int32`;`s:x86state`;`goal:x86state->bool`]) THEN
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
    SUBGOAL_THEN `a:ht_plain_type = b` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    ht_alpha_apply HT_ALPHA_ABS_WALK
      (ht_alpha_data @ ht_alpha_ids @ ht_alpha_env_args @ [`fl:int64`;`fr:int64`;`n:string`;
       `m:string`;`b:ht_plain_type`;`t:x86state`;`goal:x86state->bool`])]);;

let HT_ALPHA_WALK = prove
 (`!pc nodes nt work K bits live g var table.
    ht_alpha_context pc nodes nt work K /\ ht_seek_ids live g var /\
    (!j. live j ==> val j < 134217728) /\ ht_alpha_rows nodes nt bits live g var table K
    ==> !p i. live i /\ g i = p ==> ht_alpha_walk pc K work bits var live g i p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_SEEK_INDUCT THEN
  X_GEN_TAC `p:ht_plain_tm` THEN STRIP_TAC THEN X_GEN_TAC `i:int32` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
  ht_alpha_take `i:int32` `u:int32` `x:int32` `tx:int32` `fx:int64` THEN
  SUBGOAL_THEN
   `ht_seek_form live g var (ht_alpha_walk pc K work bits var live g) i (g i) u x`
   ASSUME_TAC THENL [MATCH_MP_TAC HT_SEEK_FORM_MORE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_alpha_walk] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_alpha_take `j:int32` `v:int32` `y:int32` `ty:int32` `fy:int64` THEN
  SUBGOAL_THEN `val(i:int32) < 134217728 /\ val(j:int32) < 134217728` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[];ALL_TAC] THEN
  ht_alpha_apply HT_ALPHA_BEGIN
    [mk_var("path",ht_alpha_list);`mask:int64`;`i:int32`;`j:int32`;`fx:int64`;
     `s:x86state`;`goal:x86state->bool`] THENL
   [GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_ALPHA_SHARED THEN
    MAP_EVERY EXISTS_TAC [`bits:string->ht_plain_type->num`;`mask:int64`;`fx:int64`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `r:x86state` THEN DISCH_TAC THEN
  ht_alpha_apply HT_ALPHA_ROUTE
    [mk_var("path",ht_alpha_list);`mask:int64`;`i:int32`;`j:int32`;`u:int32`;`v:int32`;
     `r:x86state`;`goal:x86state->bool`] THENL
   [GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_ALPHA_LEAF_OK THEN
    MAP_EVERY EXISTS_TAC [`live:int32->bool`;`var:string->ht_plain_type->int32`;
      mk_var("path",ht_alpha_list)] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_SEEK_FORM_LEAF THEN
    MAP_EVERY EXISTS_TAC [`live:int32->bool`;`g:int32->ht_plain_tm`;
      `\k:int32. \t:ht_plain_tm. T`;`u:int32`;`x:int32`] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
    ht_alpha_apply HT_ALPHA_DESCEND
     (ht_alpha_data @ [`table:int32->ht_plain_type`;`i:int32`;`j:int32`;
       `(g:int32->ht_plain_tm) i`;`(g:int32->ht_plain_tm) j`;`u:int32`;`v:int32`;
       `x:int32`;`y:int32`] @ ht_alpha_env_args @ [`t:x86state`;`goal:x86state->bool`])]);;
