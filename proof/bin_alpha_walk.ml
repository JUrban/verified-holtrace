(* The induction hypothesis covers a whole left subtree against any
   live right-hand term. On success it restores the caller's exact path
   and mask. On failure it returns directly to the reject instruction. *)
needs "../../proof/bin_alpha_save.ml";;

let ht_alpha_walk = new_definition
 `ht_alpha_walk pc K work bits var live g i p <=>
    !j es path mask s goal.
      live j /\ ht_alpha_env g var path es /\ ht_alpha_mask bits mask es /\
      ht_alpha_at pc K work path mask i j s /\
      (!u. K u /\ read RIP u = word(pc+252) ==> eventually x86 goal u) /\
      (!u. ht_alpha_done pc K work path mask u /\ ht_alpha_eq es p (g j)
           ==> eventually x86 goal u)
      ==> eventually x86 goal s`;;

let ht_alpha_pairs = `:((string#ht_plain_type)#(string#ht_plain_type))list`;;

let ht_alpha_walk_tac name j es path mask s =
  USE_THEN name (fun th -> MATCH_MP_TAC(SPECL [j;es;path;mask;s;`goal:x86state->bool`]
      (REWRITE_RULE[ht_alpha_walk] th))) THEN
  REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC;CONJ_TAC]);;

let HT_ALPHA_APP_WALK = prove
 (`!pc nodes nt work K.
    ht_alpha_context pc nodes nt work K ==>
    !bits var live g l r x y es path mask s goal.
      ht_alpha_walk pc K work bits var live g l (g l) /\
      ht_alpha_walk pc K work bits var live g x (g x) /\
      live r /\ live y /\ val x < 134217728 /\ val y < 134217728 /\
      ht_alpha_env g var path es /\ ht_alpha_mask bits mask es /\
      ht_alpha_at pc K work (CONS (x,y,word 0) path) mask l r s /\
      (!u. K u /\ read RIP u = word(pc+252) ==> eventually x86 goal u) /\
      (!u. ht_alpha_done pc K work path mask u /\
           ht_alpha_eq es (HAppM (g l) (g x)) (HAppM (g r) (g y)) ==> eventually x86 goal u)
      ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "left")
    (CONJUNCTS_THEN2 (LABEL_TAC "right") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ht_alpha_env g var (CONS (x,y,word 0) path) es` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_alpha_env_RULES];ALL_TAC] THEN
  ht_alpha_walk_tac "left" `r:int32` (mk_var("es",ht_alpha_pairs))
    `CONS (x:int32,y:int32,word 0:int64) path` `mask:int64` `s:x86state` THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  ht_alpha_context_tac HT_ALPHA_POP
    [mk_var("path",ht_alpha_list);`x:int32`;`y:int32`;`word 0:int64`;`mask:int64`;
     `u:x86state`;`goal:x86state->bool`] THEN
  ASM_SIMP_TAC[HT_SEEK_MARK] THEN X_GEN_TAC `v:x86state` THEN DISCH_TAC THEN
  ht_alpha_walk_tac "right" `y:int32` (mk_var("es",ht_alpha_pairs))
    (mk_var("path",ht_alpha_list)) `mask:int64` `v:x86state` THEN
  GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[HT_ALPHA_COMB]);;

let HT_ALPHA_ABS_WALK = prove
 (`!pc nodes nt work K.
    ht_alpha_context pc nodes nt work K ==>
    !bits var live g l r x y es path mask a b n m ty s goal.
      ht_alpha_walk pc K work bits var live g x (g x) /\
      live l /\ live r /\ live y /\ val l < 134217728 /\ val r < 134217728 /\
      g l = HVarM (ht_user n) ty /\ g r = HVarM (ht_user m) ty /\
      ht_seek_ids live g var /\ ht_bin_filter bits (g l) a /\ ht_bin_filter bits (g r) b /\
      ht_alpha_env g var path es /\ ht_alpha_mask bits mask es /\
      ht_alpha_at pc K work (CONS (ht_seek_mark l,ht_seek_mark r,mask) path)
        (ht_alpha_grow l r mask a b) x y s /\
      (!u. K u /\ read RIP u = word(pc+252) ==> eventually x86 goal u) /\
      (!u. ht_alpha_done pc K work path mask u /\
           ht_alpha_eq es (HAbsM (ht_user n) ty (g x)) (HAbsM (ht_user m) ty (g y))
           ==> eventually x86 goal u)
      ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "body") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_alpha_env g var (CONS (ht_seek_mark l,ht_seek_mark r,mask) path)
        (CONS ((ht_user n,ty),(ht_user m,ty)) es)` ASSUME_TAC THENL
   [MATCH_MP_TAC (last(CONJUNCTS (SPEC_ALL ht_alpha_env_RULES))) THEN ASM_MESON_TAC[ht_seek_ids];ALL_TAC] THEN
  MP_TAC (INST [`n:string`,`x:string`;`m:string`,`y:string`;`ty:ht_plain_type`,`a:ht_plain_type`;
     `l:int32`,`i:int32`;`r:int32`,`j:int32`;`a:int64`,`fx:int64`;`b:int64`,`fy:int64`]
      (SPEC_ALL HT_ALPHA_MASK_BIND)) THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  ht_alpha_walk_tac "body" `y:int32`
    `CONS ((ht_user n,ty:ht_plain_type),(ht_user m,ty)) es`
    `CONS (ht_seek_mark l,ht_seek_mark r,mask:int64) path`
    `ht_alpha_grow l r mask a b` `s:x86state` THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  ht_alpha_context_tac HT_ALPHA_POP
    [mk_var("path",ht_alpha_list);`ht_seek_mark l`;`ht_seek_mark r`;`mask:int64`;
     `ht_alpha_grow l r mask a b`;`u:x86state`;`goal:x86state->bool`] THEN
  REWRITE_TAC[CONJUNCT1 HT_SEEK_MARK] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[HT_ALPHA_ABS]);;
