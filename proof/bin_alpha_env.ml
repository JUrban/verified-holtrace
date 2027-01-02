(* The work list interleaves pending right subtrees and binder pairs.
   Its interpretation erases the pending pairs, leaving just the two
   stacks of typed names used by ht_fast_compare. *)
needs "../../proof/bin_alpha_push.ml";;

let ht_alpha_scan = new_recursive_definition list_RECURSION
 `(ht_alpha_scan [] (i:int32) j <=> i = j) /\
  (ht_alpha_scan (CONS (h:int32#int32#int64) path) i j <=>
     if FST h = ht_seek_mark i \/ FST(SND h) = ht_seek_mark j
     then FST h = ht_seek_mark i /\ FST(SND h) = ht_seek_mark j
     else ht_alpha_scan path i j)`;;

let ht_alpha_env_RULES,ht_alpha_env_INDUCT,ht_alpha_env_CASES =
 new_inductive_definition
 `ht_alpha_env (g:int32->ht_plain_tm) (var:string->ht_plain_type->int32)
     ([]:(int32#int32#int64)list) [] /\
  (!i j d path es. val i < 134217728 /\ val j < 134217728 /\ ht_alpha_env g var path es ==>
      ht_alpha_env g var (CONS (i,j,d) path) es) /\
  (!i j d x y a path es.
      val i < 134217728 /\ val j < 134217728 /\
      g i = HVarM (ht_user x) a /\ g j = HVarM (ht_user y) a /\
      var x a = i /\ var y a = j /\ ht_alpha_env g var path es ==>
      ht_alpha_env g var (CONS (ht_seek_mark i,ht_seek_mark j,d) path)
        (CONS ((ht_user x,a),(ht_user y,a)) es))`;;

let HT_ALPHA_MARK_EQ = prove
 (`!i j:int32. val i < 134217728 /\ val j < 134217728 ==>
    (ht_seek_mark i = ht_seek_mark j <=> i = j)`,
  MESON_TAC[HT_SEEK_MARK]);;

let HT_ALPHA_UNMARKED = prove
 (`!i j. val i < 134217728 ==> ~(i = ht_seek_mark j)`,
  MESON_TAC[HT_SEEK_MARK]);;

let HT_ALPHA_USERS = prove
 (`!g var path es. ht_alpha_env g var path es ==>
     (!x a. MEM (x,a) (MAP FST es) ==> ?name. x = ht_user name) /\
     (!x a. MEM (x,a) (MAP SND es) ==> ?name. x = ht_user name)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_alpha_env_INDUCT THEN
  REWRITE_TAC[MEM;MAP;PAIR_EQ] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let ht_alpha_resolution = new_definition
 `ht_alpha_resolution (g:int32->ht_plain_tm) es i j <=>
   (i = j /\
    (!x a. g i = HVarM (ht_user x) a ==>
       ~MEM (ht_user x,a) (MAP FST es) /\ ~MEM (ht_user x,a) (MAP SND es))) \/
   (?x a y b. g i = HVarM (ht_user x) a /\ g j = HVarM (ht_user y) b /\
              ht_fast_bound es (ht_user x,a) (ht_user y,b))`;;

let HT_ALPHA_MISS = prove
 (`!g var es i j l r x y a.
    ht_alpha_resolution g es i j /\
    (!n b. g i = HVarM (ht_user n) b ==> var n b = i) /\
    (!n b. g j = HVarM (ht_user n) b ==> var n b = j) /\
    var x a = l /\ var y a = r /\ ~(l = i) /\ ~(r = j) ==>
    ht_alpha_resolution g (CONS ((ht_user x,a),(ht_user y,a)) es) i j`,
  REWRITE_TAC[ht_alpha_resolution;MAP;MEM;ht_fast_bound;PAIR_EQ;HT_NAMESPACES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_MESON_TAC[];
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`x':string`;`a':ht_plain_type`;`y':string`;`b:ht_plain_type`] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[]]);;

let HT_ALPHA_RESOLVE = prove
 (`!g var path es. ht_alpha_env g var path es ==>
    !i j. val i < 134217728 /\ val j < 134217728 /\
    (!n b. g i = HVarM (ht_user n) b ==> var n b = i) /\
    (!n b. g j = HVarM (ht_user n) b ==> var n b = j) /\
    ht_alpha_scan path i j ==> ht_alpha_resolution g es i j`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ht_alpha_env_INDUCT THEN
  REWRITE_TAC[ht_alpha_scan] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[ht_alpha_resolution;MAP;MEM];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[HT_ALPHA_UNMARKED];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`l:int32`;`r:int32`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (fun th ->
      if is_cond(concl th) then MP_TAC th else ASSUME_TAC th)) THEN
    ASM_SIMP_TAC[HT_ALPHA_MARK_EQ] THEN COND_CASES_TAC THEN STRIP_TAC THENL
     [REWRITE_TAC[ht_alpha_resolution] THEN DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC [`x:string`;`a:ht_plain_type`;`y:string`;`a:ht_plain_type`] THEN
      REWRITE_TAC[ht_fast_bound] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC HT_ALPHA_MISS THEN
      MAP_EVERY EXISTS_TAC [`var:string->ht_plain_type->int32`;`i:int32`;`j:int32`] THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]]);;
