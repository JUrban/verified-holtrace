(* Inserting either kind of entry leaves the old prefix intact. A failed
   binder type comparison may have made the writes before rejecting. *)
needs "../../proof/bin_alpha_route.ml";;

let HT_ALPHA_AFTER_PUSH = prove
 (`!pc nodes nt work K path mask s t.
    ht_alpha_context pc nodes nt work K /\ ht_alpha_have K work path mask s /\
    LENGTH path < 134217728 /\ ht_alpha_push work (ht_alpha_pos(LENGTH path)) s t
    ==> K t /\ ht_alpha_path work path t`,
  REWRITE_TAC[ht_alpha_context;ht_alpha_have] THEN
  MESON_TAC[HT_ALPHA_PATH_BELOW;LE_REFL]);;

let HT_ALPHA_ROOM = prove
 (`!pc nodes nt work K path.
    ht_alpha_context pc nodes nt work K /\ LENGTH (path:(int32#int32#int64)list) < 134217728
    ==> nonoverlapping (word pc,LENGTH ht_bin_alpha_mc) (ht_alpha_slot work (ht_alpha_pos(LENGTH path)) 0,16) /\
       (!i:int32. val i < 134217728 ==>
          nonoverlapping (ht_bin_slot nodes i 4,4) (ht_alpha_slot work (ht_alpha_pos(LENGTH path)) 0,16) /\
          nonoverlapping (ht_bin_slot nodes i 8,8) (ht_alpha_slot work (ht_alpha_pos(LENGTH path)) 0,16) /\
          nonoverlapping (ht_bin_index nt i,4) (ht_alpha_slot work (ht_alpha_pos(LENGTH path)) 0,16))`,
  REWRITE_TAC[ht_alpha_context] THEN MESON_TAC[]);;

let HT_ALPHA_SAVE_APP = prove
 (`!pc nodes nt work K.
    ht_alpha_context pc nodes nt work K ==>
    !path mask i j l r x y s goal.
    ht_alpha_branch pc K work path mask i j (word_or l (word 1610612736))
      (word_or r (word 1610612736)) s /\
    LENGTH path < 134217728 /\ val j < 134217728 /\ val l < 134217728 /\
    val r < 134217728 /\ val (x:int32) < 134217728 /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes i 4)) t = x) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes j 4)) t = y) /\
    (!t. ht_alpha_at pc K work (CONS (x,y,word 0) path) mask l r t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_alpha_branch] THEN STRIP_TAC THEN HT_BIN_HAVE HT_ALPHA_K THEN
  HT_BIN_HAVE HT_ALPHA_ROOM THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`work:int64`;`i:int32`;`j:int32`;
    `word_or l (word 1610612736):int32`;`word_or r (word 1610612736):int32`;
    `x:int32`;`y:int32`;`mask:int64`;ht_alpha_depth] HT_ALPHA_APP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ALL];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[HT_SEEK_MARK];ALL_TAC] THEN
  ASM_SIMP_TAC[HT_SEEK_MARK] THEN GEN_TAC THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_ALPHA_AFTER_PUSH THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ht_alpha_at;ht_alpha_have;ht_alpha_path;HT_ALPHA_POS;LENGTH;
    HT_SEEK_MARK;ARITH_RULE `n < k ==> SUC n <= k`]);;

let HT_ALPHA_SAVE_BIND = prove
 (`!pc nodes nt work K.
    ht_alpha_context pc nodes nt work K ==>
    !path mask i j l r x y a b tx ty s goal.
    ht_alpha_branch pc K work path mask i j (ht_seek_mark l) (ht_seek_mark r) s /\
    LENGTH path < 134217728 /\ val i < 134217728 /\ val j < 134217728 /\
    val l < 134217728 /\ val r < 134217728 /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes i 4)) t = x) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes j 4)) t = y) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_index nt l)) t = tx) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_index nt r)) t = ty) /\
    (!t. K t ==> read (memory :> bytes64 (ht_bin_slot nodes l 8)) t = a) /\
    (!t. K t ==> read (memory :> bytes64 (ht_bin_slot nodes r 8)) t = b) /\
    (!t. K t /\ read RIP t = word(pc+252) ==> eventually x86 goal t) /\
    (!t. tx = ty /\ ht_alpha_at pc K work (CONS (ht_seek_mark l,ht_seek_mark r,mask) path)
            (ht_alpha_grow l r mask a b) x y t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_alpha_branch;CONJUNCT1 HT_SEEK_MARK] THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_ALPHA_K THEN HT_BIN_HAVE HT_ALPHA_ROOM THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`nt:int64`;`work:int64`;`i:int32`;`j:int32`;
    `ht_seek_mark l`;`ht_seek_mark r`;`x:int32`;`y:int32`;`a:int64`;`b:int64`;
    `tx:int32`;`ty:int32`;`mask:int64`;ht_alpha_depth] HT_ALPHA_BIND) THEN
  ASM_SIMP_TAC[HT_SEEK_MARK;ALL] THEN DISCH_THEN HT_BIN_CHAIN_TAC THENL
   [ASM_SIMP_TAC[];ALL_TAC] THEN
  GEN_TAC THEN COND_CASES_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_ALPHA_AFTER_PUSH THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ht_alpha_at;ht_alpha_have;ht_alpha_path;HT_ALPHA_POS;LENGTH;
       HT_SEEK_MARK;ARITH_RULE `n < k ==> SUC n <= k`];ASM_MESON_TAC[]]);;
