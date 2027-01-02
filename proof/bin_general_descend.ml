(* Dispatch with a fixed book. A constructor push or pop changes only
   the path. Assignment growth happens in the recursive calls. *)
needs "../../proof/bin_general_walk.ml";;

let ht_gg_data =
 [`bits:string->ht_plain_type->num`;`active:int64`;`var:string->ht_plain_type->int32`;
  `live:int32->bool`;`g:int32->ht_plain_tm`];;

let ht_gg_env_args =
 [mk_var("env",ht_alpha_pairs);mk_var("path",ht_alpha_list);`mask:int64`];;

let ht_gg_use th args =
  let rule = SPECL [`pc:num`;`nodes:int64`;`nt:int64`;`work:int64`;`J:x86state->bool`;
      `D:ht_match_book->x86state->bool`] th in
  ht_alpha_apply rule args;;

let HT_GG_DESCEND = prove
 (`!pc nodes nt work J D.
    (!c. ht_gg_context pc nodes nt work (D c)) ==>
    !bits active var live g table i j p q u v x y env path mask z s goal.
    ht_alpha_rows nodes nt bits live g var table (D z) /\ ht_seek_ids live g var /\
    (!k. live k ==> val k < 134217728) /\ live i /\ live j /\
    ht_seek_form live g var (ht_gg_walk pc J D work bits active var live g) i p u x /\
    ht_seek_form live g var (\k t. T) j q v y /\
    (!t. D z t ==> read (memory :> bytes32 (ht_bin_slot nodes i 4)) t = x) /\
    (!t. D z t ==> read (memory :> bytes32 (ht_bin_slot nodes j 4)) t = y) /\
    ht_alpha_env g var path env /\ ht_ex_live live path /\ ht_gg_mask bits active mask env /\
    ~(val u < 1610612736) /\ ht_alpha_agree u v /\ LENGTH path < 134217728 /\
    ht_alpha_branch pc (D z) work path mask i j u v s /\
    (!t. J t /\ read RIP t = word(pc+252) ==> eventually x86 goal t) /\
    (!t. D z t /\ read RIP t = word(pc+252) ==> eventually x86 goal t) /\
    (!c t. ht_mb_extends z c /\ ht_alpha_done pc (D c) work path mask t /\
           ht_gg_match bits active g c env p q ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o SPEC `z:ht_match_book` o check
    (fun th -> is_forall(concl th) && can (find_term ((=) `ht_gg_context`)) (concl th))) THEN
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
   [ht_alpha_apply HT_GG_SAVE_APP
      ([mk_var("path",ht_alpha_list);`mask:int64`;`i:int32`;`j:int32`] @ ht_alpha_ids @
       [`s:x86state`;`goal:x86state->bool`]) THEN
    X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
    ht_gg_use HT_GG_APP_WALK
      (ht_gg_data @ ht_alpha_ids @ ht_gg_env_args @ [`z:ht_match_book`;`t:x86state`;`goal:x86state->bool`]);
    ht_alpha_take `l:int32` `ul:int32` `vl:int32` `tl:int32` `fl:int64` THEN
    ht_alpha_take `r:int32` `ur:int32` `vr:int32` `tr:int32` `fr:int64` THEN
    ht_alpha_apply HT_GG_SAVE_BIND
      ([mk_var("path",ht_alpha_list);`mask:int64`;`i:int32`;`j:int32`] @ ht_alpha_ids @
       [`fl:int64`;`fr:int64`;`tl:int32`;`tr:int32`;`s:x86state`;`goal:x86state->bool`]) THEN
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
    SUBGOAL_THEN `a:ht_plain_type = b` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    ht_gg_use HT_GG_ABS_WALK
      (ht_gg_data @ ht_alpha_ids @ ht_gg_env_args @ [`fl:int64`;`fr:int64`;`n:string`;
       `m:string`;`b:ht_plain_type`;`z:ht_match_book`;`t:x86state`;`goal:x86state->bool`])]);;

