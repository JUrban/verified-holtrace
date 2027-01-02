(* The assignment can grow between siblings. The left child's comparison
   is lifted to the final book before applying application congruence. *)
needs "../../proof/bin_general_scan.ml";;

let ht_gg_walk = new_definition
 `ht_gg_walk pc J D work bits active var live g i p <=>
    !b j env path mask s goal.
      live j /\ ht_alpha_env g var path env /\ ht_ex_live live path /\
      ht_gg_mask bits active mask env /\ ht_alpha_at pc (D b) work path mask i j s /\
      (!u. J u /\ read RIP u = word(pc+252) ==> eventually x86 goal u) /\
      (!c u. ht_mb_extends b c /\ ht_alpha_done pc (D c) work path mask u /\
             ht_gg_match bits active g c env p (g j) ==> eventually x86 goal u)
      ==> eventually x86 goal s`;;

let ht_gg_service = new_definition
 `ht_gg_service pc J D work bits active live g var <=>
    !b i j env path mask s goal.
      live i /\ live j /\ ht_alpha_env g var path env /\ ht_ex_live live path /\
      ht_alpha_have (D b) work path mask s /\ read RIP s = word(pc+308) /\
      read RDX s = word_zx (ht_seek_mark i) /\ read RCX s = word_zx (ht_seek_mark j) /\
      (!u. J u /\ read RIP u = word(pc+252) ==> eventually x86 goal u) /\
      (!c u. ht_mb_extends b c /\ ht_alpha_done pc (D c) work path mask u /\
             ht_mb_match bits active g c (g i) (g j) /\
             (!y a. MEM (y,a) (MAP SND env) ==> ~ht_view_free y a (ht_plain_view (g j)))
             ==> eventually x86 goal u)
      ==> eventually x86 goal s`;;

let ht_gg_walk_tac name b j env path mask s =
  USE_THEN name (fun th -> MATCH_MP_TAC(SPECL [b;j;env;path;mask;s;`goal:x86state->bool`]
      (REWRITE_RULE[ht_gg_walk] th))) THEN
  REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC;CONJ_TAC]);;

let ht_gg_pop b args =
  FIRST_ASSUM (fun th -> MATCH_MP_TAC (SPECL args (MATCH_MP HT_GG_POP (SPEC b th)))) THEN
  ASM_REWRITE_TAC[];;

let HT_GG_APP_WALK = prove
 (`!pc nodes nt work J D.
    (!c. ht_gg_context pc nodes nt work (D c)) ==>
    !bits active var live g l r x y env path mask b s goal.
      ht_gg_walk pc J D work bits active var live g l (g l) /\
      ht_gg_walk pc J D work bits active var live g x (g x) /\
      live r /\ live y /\ val x < 134217728 /\ val y < 134217728 /\
      ht_alpha_env g var path env /\ ht_ex_live live path /\ ht_gg_mask bits active mask env /\
      ht_alpha_at pc (D b) work (CONS (x,y,word 0) path) mask l r s /\
      (!u. J u /\ read RIP u = word(pc+252) ==> eventually x86 goal u) /\
      (!c u. ht_mb_extends b c /\ ht_alpha_done pc (D c) work path mask u /\
          ht_gg_match bits active g c env (HAppM (g l) (g x)) (HAppM (g r) (g y))
          ==> eventually x86 goal u)
      ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "left")
    (CONJUNCTS_THEN2 (LABEL_TAC "right") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ht_alpha_env g var (CONS (x,y,word 0) path) env /\
                ht_ex_live live (CONS (x:int32,y:int32,word 0:int64) path)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[ht_alpha_env_RULES];ASM_SIMP_TAC[ht_ex_live;ALL;HT_SEEK_MARK] THEN
     ASM_MESON_TAC[ht_ex_live]];ALL_TAC] THEN
  ht_gg_walk_tac "left" `b:ht_match_book` `r:int32` (mk_var("env",ht_alpha_pairs))
    `CONS (x:int32,y:int32,word 0:int64) path` `mask:int64` `s:x86state` THEN
  X_GEN_TAC `c:ht_match_book` THEN X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  ht_gg_pop `c:ht_match_book`
    [mk_var("path",ht_alpha_list);`x:int32`;`y:int32`;`word 0:int64`;`mask:int64`;
     `u:x86state`;`goal:x86state->bool`] THEN
  ASM_SIMP_TAC[HT_SEEK_MARK] THEN X_GEN_TAC `v:x86state` THEN DISCH_TAC THEN
  ht_gg_walk_tac "right" `c:ht_match_book` `y:int32` (mk_var("env",ht_alpha_pairs))
    (mk_var("path",ht_alpha_list)) `mask:int64` `v:x86state` THEN
  X_GEN_TAC `d:ht_match_book` THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `d:ht_match_book`) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[HT_MB_EXTENDS];MATCH_MP_TAC HT_GG_APP THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_GG_EXTEND]]);;

let HT_GG_ABS_WALK = prove
 (`!pc nodes nt work J D.
    (!c. ht_gg_context pc nodes nt work (D c)) ==>
    !bits active var live g l r x y env path mask fx fy n m ty b s goal.
      ht_gg_walk pc J D work bits active var live g x (g x) /\
      live l /\ live r /\ live y /\ val l < 134217728 /\ val r < 134217728 /\
      g l = HVarM (ht_user n) ty /\ g r = HVarM (ht_user m) ty /\
      ht_seek_ids live g var /\ ht_bin_filter bits (g l) fx /\ ht_bin_filter bits (g r) fy /\
      ht_alpha_env g var path env /\ ht_ex_live live path /\ ht_gg_mask bits active mask env /\
      ht_alpha_at pc (D b) work (CONS (ht_seek_mark l,ht_seek_mark r,mask) path)
        (ht_alpha_grow l r mask fx fy) x y s /\
      (!u. J u /\ read RIP u = word(pc+252) ==> eventually x86 goal u) /\
      (!c u. ht_mb_extends b c /\ ht_alpha_done pc (D c) work path mask u /\
          ht_gg_match bits active g c env (HAbsM (ht_user n) ty (g x)) (HAbsM (ht_user m) ty (g y))
           ==> eventually x86 goal u)
      ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "body") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_alpha_env g var (CONS (ht_seek_mark l,ht_seek_mark r,mask) path)
        (CONS ((ht_user n,ty),(ht_user m,ty)) env) /\
        ht_ex_live live (CONS (ht_seek_mark l,ht_seek_mark r,mask) path)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC (last(CONJUNCTS (SPEC_ALL ht_alpha_env_RULES))) THEN ASM_MESON_TAC[ht_seek_ids];
      ASM_SIMP_TAC[ht_ex_live;ALL;HT_SEEK_MARK] THEN ASM_MESON_TAC[ht_ex_live]];ALL_TAC] THEN
  MP_TAC (SPECL [`bits:string->ht_plain_type->num`;`active:int64`;`mask:int64`;mk_var("env",ht_alpha_pairs);
           `l:int32`;`r:int32`;`g:int32->ht_plain_tm`;`n:string`;`m:string`;`ty:ht_plain_type`;
           `fx:int64`;`fy:int64`] (CONJUNCT2 HT_GG_MASK)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  ht_gg_walk_tac "body" `b:ht_match_book` `y:int32`
    `CONS ((ht_user n,ty:ht_plain_type),(ht_user m,ty)) env`
    `CONS (ht_seek_mark l,ht_seek_mark r,mask:int64) path`
    `ht_alpha_grow l r mask fx fy` `s:x86state` THEN
  X_GEN_TAC `c:ht_match_book` THEN X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  ht_gg_pop `c:ht_match_book`
    [mk_var("path",ht_alpha_list);`ht_seek_mark l`;`ht_seek_mark r`;`mask:int64`;
     `ht_alpha_grow l r mask fx fy`;`u:x86state`;`goal:x86state->bool`] THEN
  REWRITE_TAC[CONJUNCT1 HT_SEEK_MARK] THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `c:ht_match_book`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_GG_ABS THEN ASM_REWRITE_TAC[]);;
