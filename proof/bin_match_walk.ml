(* The induction invariant allows the book to grow. A successful child
   comparison remains valid when its sibling fixes more variables. A
   retry transfers just the well-formed extension, never a partial match. *)
needs "../../proof/bin_match_branch.ml";;

let ht_mt_retry = new_definition
 `ht_mt_retry pc K ctx st mask es bits live g b goal <=>
    !c t. ht_mb_extends b c /\ ht_mb_valid es bits mask live g c /\
          K t /\ ht_mm_mem ctx st mask c t /\ read RIP t = word(pc+227)
          ==> eventually x86 goal t`;;

let ht_mt_ok = new_definition
 `ht_mt_ok pc K ctx work st mask es bits live g path b p q goal <=>
    !c t. ht_mb_extends b c /\ ht_mb_valid es bits mask live g c /\
          ht_mt_done pc K ctx work st mask path c t /\ ht_mb_match bits mask g c p q
          ==> eventually x86 goal t`;;

let ht_mt_walk = new_definition
 `ht_mt_walk pc K ctx work st mask es bits live g i p <=>
    !j path b s goal.
      live j /\ ht_mb_valid es bits mask live g b /\
      ht_mt_at pc K ctx work st mask path b i j s /\
      (!t. K t /\ read RIP t = word(pc+370) ==> eventually x86 goal t) /\
      ht_mt_retry pc K ctx st mask es bits live g b goal /\
      ht_mt_ok pc K ctx work st mask es bits live g path b p (g j) goal
      ==> eventually x86 goal s`;;

let HT_MT_RETRY_EXTEND = prove
 (`!pc K ctx st mask es bits live g b c goal.
    ht_mt_retry pc K ctx st mask es bits live g b goal /\ ht_mb_extends b c
    ==> ht_mt_retry pc K ctx st mask es bits live g c goal`,
  REWRITE_TAC[ht_mt_retry] THEN MESON_TAC[el 1 (CONJUNCTS HT_MB_EXTENDS)]);;

let ht_mt_recur name j path b s =
  USE_THEN name (fun th -> MATCH_MP_TAC(SPECL [j;path;b;s;`goal:x86state->bool`]
      (REWRITE_RULE[ht_mt_walk] th))) THEN ht_mt_done_tac;;

let ht_mt_result kind c =
  ht_mt_reg (fst(strip_comb(lhs(snd(strip_forall(concl kind))))))
    (fun th -> MATCH_MP_TAC(SPEC c (REWRITE_RULE[kind] th))) THEN ht_mt_done_tac;;

let ht_mt_ok_start c =
  REWRITE_TAC[ht_mt_ok] THEN X_GEN_TAC c THEN X_GEN_TAC `u:x86state` THEN STRIP_TAC;;

let ht_mt_join b =
  MATCH_MP_TAC(el 1 (CONJUNCTS HT_MB_EXTENDS)) THEN EXISTS_TAC b THEN ht_mt_done_tac;;

let HT_MT_SHORT = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask es bits live g path b l r x y f s goal.
    ht_mt_walk pc K ctx work st mask es bits live g x (g x) /\
    live y /\ ht_mb_valid es bits mask live g b /\
    ht_mt_at pc K ctx work st mask path b x y s /\
    ht_bin_filter bits (g r) f /\ r = l /\ word_and f mask = word 0 /\
    (!t. K t /\ read RIP t = word(pc+370) ==> eventually x86 goal t) /\
    ht_mt_retry pc K ctx st mask es bits live g b goal /\
    ht_mt_ok pc K ctx work st mask es bits live g path b
      (HAppM (g l) (g x)) (HAppM (g r) (g y)) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "right") STRIP_ASSUME_TAC) THEN
  ht_mt_recur "right" `y:int32` ht_mt_path_arg `b:ht_match_book` `s:x86state` THEN
  ht_mt_ok_start `c:ht_match_book` THEN ht_mt_result ht_mt_ok `c:ht_match_book` THEN
  MATCH_MP_TAC HT_MB_COMB THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_MB_SKIP THEN EXISTS_TAC `f:int64` THEN ASM_MESON_TAC[];FIRST_ASSUM ACCEPT_TAC]);;

let HT_MT_BOTH = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask es bits live g path b l r x y s goal.
    ht_mt_walk pc K ctx work st mask es bits live g l (g l) /\
    ht_mt_walk pc K ctx work st mask es bits live g x (g x) /\
    live r /\ live y /\ ht_mb_valid es bits mask live g b /\
    ht_mt_at pc K ctx work st mask (CONS (x,y) path) b l r s /\
    (!t. K t /\ read RIP t = word(pc+370) ==> eventually x86 goal t) /\
    ht_mt_retry pc K ctx st mask es bits live g b goal /\
    ht_mt_ok pc K ctx work st mask es bits live g path b
      (HAppM (g l) (g x)) (HAppM (g r) (g y)) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "left")
    (CONJUNCTS_THEN2 (LABEL_TAC "right") STRIP_ASSUME_TAC)) THEN
  ht_mt_recur "left" `r:int32` `CONS (x:int32,y:int32) path` `b:ht_match_book` `s:x86state` THEN
  ht_mt_ok_start `c:ht_match_book` THEN
  ht_mt_apply HT_MT_POP [`st:int32`;`mask:int64`;ht_mt_path_arg;`c:ht_match_book`;
    `x:int32`;`y:int32`;`u:x86state`;`goal:x86state->bool`] THEN
  X_GEN_TAC `v:x86state` THEN DISCH_TAC THEN HT_BIN_HAVE HT_MT_RETRY_EXTEND THEN
  ht_mt_recur "right" `y:int32` ht_mt_path_arg `c:ht_match_book` `v:x86state` THEN
  REWRITE_TAC[ht_mt_ok] THEN X_GEN_TAC `d:ht_match_book` THEN GEN_TAC THEN STRIP_TAC THEN
  ht_mt_result ht_mt_ok `d:ht_match_book` THENL
   [ht_mt_join `c:ht_match_book`;
    MATCH_MP_TAC HT_MB_COMB THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_MB_EXTEND THEN EXISTS_TAC `c:ht_match_book` THEN ht_mt_done_tac;
      FIRST_ASSUM ACCEPT_TAC]]);;

let HT_MT_UNDER = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask es bits live g path b l x y n a f s goal.
    ht_mt_walk pc K ctx work st mask es bits live g x (g x) /\
    live l /\ live y /\ g l = HVarM (ht_user n) a /\ ht_bin_filter bits (g l) f /\
    ht_mb_valid es bits mask live g b /\
    ht_mt_at pc K ctx work st mask path (ht_mb_pass b l f) x y s /\
    (!t. K t /\ read RIP t = word(pc+370) ==> eventually x86 goal t) /\
    ht_mt_retry pc K ctx st mask es bits live g b goal /\
    ht_mt_ok pc K ctx work st mask es bits live g path b
      (HAbsM (ht_user n) a (g x)) (HAbsM (ht_user n) a (g y)) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "body") STRIP_ASSUME_TAC) THEN
  HT_BIN_HAVE HT_MB_VALID_PASS THEN
  ASSUME_TAC (SPECL [`b:ht_match_book`;`l:int32`;`f:int64`] (el 2 (CONJUNCTS HT_MB_EXTENDS))) THEN
  HT_BIN_HAVE HT_MT_RETRY_EXTEND THEN
  ht_mt_recur "body" `y:int32` ht_mt_path_arg `ht_mb_pass b l f` `s:x86state` THEN
  ht_mt_ok_start `c:ht_match_book` THEN ht_mt_result ht_mt_ok `c:ht_match_book` THENL
   [ht_mt_join `ht_mb_pass b l f`;
    MATCH_MP_TAC HT_MB_ABS THEN EXISTS_TAC `l:int32` THEN ht_mt_done_tac THEN
    UNDISCH_TAC `ht_mb_extends (ht_mb_pass b l f) c` THEN
    REWRITE_TAC[ht_mb_extends;ht_mb_pass;ht_mb_passed;MEM] THEN MESON_TAC[]]);;
