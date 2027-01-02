(* The induction hypothesis describes a complete subtree. It either
   transfers to the conservative return or restores the incoming path
   exactly and accounts for every free variable selected by the query. *)
needs "../../proof/bin_seek_step.ml";;

let ht_seek_walk = new_definition
 `ht_seek_walk pc K work query var i t <=>
    !path s goal.
      ht_seek_at pc K work path i s /\
      (!u. K u /\ read RIP u = word(pc+136) ==> eventually x86 goal u) /\
      (!u. ht_seek_done pc K work path u /\ ht_seek_clear query var path t
           ==> eventually x86 goal u)
      ==> eventually x86 goal s`;;

let ht_seek_walk_tac name path s =
  USE_THEN name (fun th -> MATCH_MP_TAC(SPECL [path;s;`goal:x86state->bool`]
      (REWRITE_RULE[ht_seek_walk] th))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC]];;

let HT_SEEK_APP_WALK = prove
 (`!pc nodes mask skip want work K.
    ht_seek_context pc nodes mask skip want work K ==>
    !query var f a x y path s goal.
      ht_seek_walk pc K work query var x f /\
      ht_seek_walk pc K work query var y a /\ ~bit 31 y /\
      ht_seek_at pc K work (CONS y path) x s /\
      (!u. K u /\ read RIP u = word(pc+136) ==> eventually x86 goal u) /\
      (!u. ht_seek_done pc K work path u /\ ht_seek_clear query var path (HAppM f a)
           ==> eventually x86 goal u)
      ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "left")
    (CONJUNCTS_THEN2 (LABEL_TAC "right") STRIP_ASSUME_TAC)) THEN
  ht_seek_walk_tac "left" `CONS (y:int32) path` `s:x86state` THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  ht_seek_context_tac HT_SEEK_POP
    [`path:int32 list`;`y:int32`;`u:x86state`;`goal:x86state->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:x86state` THEN DISCH_TAC THEN
  ht_seek_walk_tac "right" `path:int32 list` `v:x86state` THEN
  GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SEEK_APP_CLEAR THEN
  EXISTS_TAC `y:int32` THEN ASM_REWRITE_TAC[]);;

let HT_SEEK_ABS_WALK = prove
 (`!pc nodes mask skip want work K.
    ht_seek_context pc nodes mask skip want work K ==>
    !live g query var v j x b path s goal.
      ht_seek_ids live g var /\ (!i. live i ==> val i < 134217728) /\
      live v /\ live j /\ g v = HVarM (ht_user x) b /\
      ht_seek_walk pc K work query var j (g j) /\
      ht_seek_at pc K work (CONS (ht_seek_mark v) path) j s /\
      (!u. K u /\ read RIP u = word(pc+136) ==> eventually x86 goal u) /\
      (!u. ht_seek_done pc K work path u /\
           ht_seek_clear query var path (HAbsM (ht_user x) b (g j))
           ==> eventually x86 goal u)
      ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (LABEL_TAC "body" o check (fun th -> fst(strip_comb(concl th)) = `ht_seek_walk`)) THEN
  ht_seek_walk_tac "body" `CONS (ht_seek_mark v) path` `s:x86state` THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  ht_seek_context_tac HT_SEEK_POP
    [`path:int32 list`;`ht_seek_mark v`;`u:x86state`;`goal:x86state->bool`] THEN
  ASM_REWRITE_TAC[CONJUNCT1 HT_SEEK_MARK] THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_SEEK_ABS_CLEAR THEN
  MAP_EVERY EXISTS_TAC [`live:int32->bool`;`v:int32`] THEN ASM_SIMP_TAC[]);;

let ht_seek_form = new_definition
 `ht_seek_form live g var good (i:int32) t (u:int32) (v:int32) <=>
    val u < 1610612736 /\ (!x a. ht_seek_free t x a ==> var x a = i) \/
    (?j. live j /\ live v /\ u = word_or j (word 1610612736) /\
         t = HAppM (g j) (g v) /\ good j (g j) /\ good v (g v)) \/
    (?j x b. live j /\ live v /\ u = ht_seek_mark j /\ g j = HVarM (ht_user x) b /\
         t = HAbsM (ht_user x) b (g v) /\ good v (g v))`;;

let HT_SEEK_FORM_LEAF = prove
 (`!live g var good i t head arg.
    ht_seek_form live g var good i t head arg /\
    (!j. live j ==> val j < 134217728) /\ val head < 1610612736
    ==> !x a. ht_seek_free t x a ==> var x a = i`,
  REWRITE_TAC[ht_seek_form] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM (fun th -> MP_TAC (MATCH_MP (CONJUNCT2 HT_SEEK_MARK)
    (MATCH_MP th (ASSUME `(live:int32->bool) j`)))) THEN
  ASM_MESON_TAC[NOT_LT]);;

let HT_SEEK_DESCEND = prove
 (`!pc nodes mask skip want work K.
    ht_seek_context pc nodes mask skip want work K ==>
    !live g query var i t head arg path s goal.
      ht_seek_ids live g var /\ (!j. live j ==> val j < 134217728) /\
      ht_seek_form live g var (ht_seek_walk pc K work query var) i t head arg /\
      1610612736 <= val head /\
      ht_seek_at pc K work (CONS (if bit 31 head then head else arg) path)
                 (if bit 31 head then arg else ht_seek_low head) s /\
      (!u. K u /\ read RIP u = word(pc+136) ==> eventually x86 goal u) /\
      (!u. ht_seek_done pc K work path u /\ ht_seek_clear query var path t
           ==> eventually x86 goal u)
      ==> eventually x86 goal s`,
  REWRITE_TAC[ht_seek_form] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_ARITH_TAC;
    ht_seek_context_tac HT_SEEK_APP_WALK
      [`query:string->ht_plain_type->bool`;`var:string->ht_plain_type->int32`;
       `(g:int32->ht_plain_tm) j`;`(g:int32->ht_plain_tm) arg`;
       `j:int32`;`arg:int32`;`path:int32 list`;`s:x86state`;`goal:x86state->bool`];
    ht_seek_context_tac HT_SEEK_ABS_WALK
      [`live:int32->bool`;`g:int32->ht_plain_tm`;`query:string->ht_plain_type->bool`;
       `var:string->ht_plain_type->int32`;`j:int32`;`arg:int32`;
       `x:string`;`b:ht_plain_type`;`path:int32 list`;`s:x86state`;`goal:x86state->bool`]] THEN
  REPEAT(FIRST_X_ASSUM (fun th ->
    if mem (lhs(concl th)) [`head:int32`;`t:ht_plain_tm`] then SUBST_ALL_TAC th
    else failwith "data")) THEN
  FIRST_ASSUM (fun th ->
    let tags = MATCH_MP (CONJUNCT2 HT_SEEK_MARK)
      (MATCH_MP th (ASSUME `(live:int32->bool) j`)) in
    RULE_ASSUM_TAC (REWRITE_RULE [CONJUNCT1 HT_SEEK_MARK;tags])) THEN
  ASM_SIMP_TAC[HT_SEEK_PLAIN]);;

let HT_SEEK_LIFT = prove
 (`!pc nodes mask skip want work K.
    ht_seek_context pc nodes mask skip want work K ==>
    !bits live g var i t.
     ht_seek_ids live g var /\ (!j. live j ==> val j < 134217728) /\
     (!s. K s ==>
       ?head arg flags. ht_seek_row nodes s i head arg flags /\
         ht_bin_filter bits t flags /\
         ht_seek_form live g var
           (ht_seek_walk pc K work (ht_seek_query bits var mask skip want) var)
           i t head arg)
     ==> ht_seek_walk pc K work (ht_seek_query bits var mask skip want) var i t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "row"))) THEN
  GEN_REWRITE_TAC I [ht_seek_walk] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "row" (MP_TAC o SPEC `s:x86state`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ht_seek_at;ht_seek_have];STRIP_TAC] THEN
  ht_seek_context_tac HT_SEEK_STEP
   [`path:int32 list`;`i:int32`;`head:int32`;`arg:int32`;`flags:int64`;
    `s:x86state`;`goal:x86state->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (DISJ_CASES_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC))) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_MESON_TAC[HT_SEEK_MISS];
      MATCH_MP_TAC HT_SEEK_LEAF_CLEAR THEN EXISTS_TAC `i:int32` THEN
      ASM_MESON_TAC[HT_SEEK_FORM_LEAF]];
    X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
    ht_seek_context_tac HT_SEEK_DESCEND
     [`live:int32->bool`;`g:int32->ht_plain_tm`;
      `ht_seek_query bits var mask skip want`;`var:string->ht_plain_type->int32`;
      `i:int32`;`t:ht_plain_tm`;`head:int32`;`arg:int32`;`path:int32 list`;
      `u:x86state`;`goal:x86state->bool`] THEN ASM_REWRITE_TAC[]]);;

let HT_SEEK_INDUCT = prove
 (`!P. (!t. (!x y. t = HAppM x y ==> P x /\ P y) /\
           (!n a y. t = HAbsM n a y ==> P y) ==> P t)
       ==> !t. P t`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ht_plain_tm_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY DISCH_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[distinctness "ht_plain_tm";injectivity "ht_plain_tm"] THEN ASM_MESON_TAC[]);;

let HT_SEEK_FORM_MORE = prove
 (`!live g var (good:int32->ht_plain_tm->bool) i t u v.
    ht_seek_form live g var (\j a. T) i t u v /\
    (!x y. t = HAppM x y ==>
           (!j. live j /\ g j = x ==> good j x) /\
           (!j. live j /\ g j = y ==> good j y)) /\
    (!n a y. t = HAbsM n a y ==> !j. live j /\ g j = y ==> good j y)
    ==> ht_seek_form live g var good i t u v`,
  REWRITE_TAC[ht_seek_form] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN2 ASSUME_TAC
     (DISJ_CASES_THEN STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[];
    DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `j:int32` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    DISJ2_TAC THEN DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`j:int32`;`x:string`;`b:ht_plain_type`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let ht_seek_store = new_definition
 `ht_seek_store nodes bits live g var s <=>
    !i. live i ==> ?head arg flags.
      ht_seek_row nodes s i head arg flags /\
      ht_bin_filter bits (g i) flags /\
      ht_seek_form live g var (\j a. T) i (g i) head arg`;;

let HT_SEEK_WALK = prove
 (`!pc nodes mask skip want work K bits live g var.
    ht_seek_context pc nodes mask skip want work K /\
    ht_seek_ids live g var /\ (!j. live j ==> val j < 134217728) /\
    (!s. K s ==> ht_seek_store nodes bits live g var s)
    ==> !t i. live i /\ g i = t ==>
           ht_seek_walk pc K work (ht_seek_query bits var mask skip want) var i t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_SEEK_INDUCT THEN
  X_GEN_TAC `t:ht_plain_tm` THEN STRIP_TAC THEN X_GEN_TAC `i:int32` THEN STRIP_TAC THEN
  ht_seek_context_tac HT_SEEK_LIFT
    [`bits:string->ht_plain_type->num`;`live:int32->bool`;`g:int32->ht_plain_tm`;
     `var:string->ht_plain_type->int32`;`i:int32`;`t:ht_plain_tm`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ht_seek_store nodes bits live g var s` MP_TAC THENL
   [ASM_MESON_TAC[];REWRITE_TAC[ht_seek_store]] THEN
  DISCH_THEN(MP_TAC o SPEC `i:int32`) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_SEEK_FORM_MORE THEN ASM_REWRITE_TAC[]);;
