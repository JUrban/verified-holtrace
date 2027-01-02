(* The scan distinguishes a match at a common binder from reaching
   the end. At the end it is enough to know the pattern is unbound.
   The service checks the entire replacement against the other stack. *)
needs "../../proof/bin_general_logic.ml";;

let ht_gg_hit = new_recursive_definition list_RECURSION
 `(ht_gg_hit [] (i:int32) j <=> F) /\
  (ht_gg_hit (CONS (h:int32#int32#int64) path) i j <=>
     if FST h = ht_seek_mark i \/ FST(SND h) = ht_seek_mark j
     then FST h = ht_seek_mark i /\ FST(SND h) = ht_seek_mark j
     else ht_gg_hit path i j)`;;

let ht_gg_open = new_definition
 `ht_gg_open path i <=>
    ALL (\h:int32#int32#int64. ~(FST h = ht_seek_mark i)) path`;;

let HT_GG_OPEN = prove
 (`!g var path env. ht_alpha_env g var path env ==>
     !i. ht_gg_open path i ==> !x a. MEM (ht_user x,a) (MAP FST env) ==> ~(var x a = i)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_alpha_env_INDUCT THEN
  REWRITE_TAC[ht_gg_open;ALL;MEM;MAP;PAIR_EQ;HT_NAMESPACES] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let HT_GG_LEFT = prove
 (`!live g var path env i.
    ht_alpha_env g var path env /\ ht_seek_ids live g var /\ live i /\
    (!x a. ht_seek_free (g i) x a ==> var x a = i) /\ ht_gg_open path i
    ==> !x a. MEM (x,a) (MAP FST env) ==> ~ht_view_free x a (ht_plain_view (g i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_ALPHA_USERS THEN
  FIRST_ASSUM (MP_TAC o SPEC `i:int32` o MATCH_MP HT_GG_OPEN) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_seek_free]);;

let ht_gg_bound = new_definition
 `ht_gg_bound (g:int32->ht_plain_tm) env i j <=>
    ?x a y b. g i = HVarM (ht_user x) a /\ g j = HVarM (ht_user y) b /\
              ht_fast_bound env (ht_user x,a) (ht_user y,b)`;;

let HT_GG_MISS_PAIR = prove
 (`!g var es i j l r x y a.
    ht_gg_bound g es i j /\
    (!n b. g i = HVarM (ht_user n) b ==> var n b = i) /\
    (!n b. g j = HVarM (ht_user n) b ==> var n b = j) /\
    var x a = l /\ var y a = r /\ ~(l = i) /\ ~(r = j) ==>
    ht_gg_bound g (CONS ((ht_user x,a),(ht_user y,a)) es) i j`,
  REWRITE_TAC[ht_gg_bound;ht_fast_bound;PAIR_EQ;HT_NAMESPACES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`x':string`;`a':ht_plain_type`;`y':string`;`b:ht_plain_type`] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let HT_GG_HIT = prove
 (`!g var path es. ht_alpha_env g var path es ==>
    !i j. val i < 134217728 /\ val j < 134217728 /\
    (!n b. g i = HVarM (ht_user n) b ==> var n b = i) /\
    (!n b. g j = HVarM (ht_user n) b ==> var n b = j) /\
    ht_gg_hit path i j ==> ht_gg_bound g es i j`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_alpha_env_INDUCT THEN
  REWRITE_TAC[ht_gg_hit] THEN REPEAT CONJ_TAC THENL
   [
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[HT_ALPHA_UNMARKED];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`l:int32`;`r:int32`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (fun th ->
      if is_cond(concl th) then MP_TAC th else ASSUME_TAC th)) THEN
    ASM_SIMP_TAC[HT_ALPHA_MARK_EQ] THEN COND_CASES_TAC THEN STRIP_TAC THENL
     [REWRITE_TAC[ht_gg_bound] THEN
      MAP_EVERY EXISTS_TAC [`x:string`;`a:ht_plain_type`;`y:string`;`a:ht_plain_type`] THEN
      REWRITE_TAC[ht_fast_bound] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC HT_GG_MISS_PAIR THEN
      MAP_EVERY EXISTS_TAC [`var:string->ht_plain_type->int32`;`i:int32`;`j:int32`] THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]]);;
