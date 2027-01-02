(* The induction returns to the pop instruction with the caller's
   original stack, even if the substitution grew on the way down. *)
needs "../../proof/bin_match_frame.ml";;

let ht_mt_path = new_recursive_definition list_RECURSION
 `(ht_mt_path work [] (s:x86state) <=> T) /\
  (ht_mt_path work (CONS (h:int32#int32) path) s <=>
     read (memory :> bytes32 (ht_match_pair work (word(LENGTH path)) 0)) s = FST h /\
     read (memory :> bytes32 (ht_match_pair work (word(LENGTH path)) 4)) s = SND h /\
     ht_mt_path work path s)`;;

let ht_mt_list = `:(int32#int32)list`;;
let ht_mt_path_arg = mk_var("path",ht_mt_list);;
let ht_mt_depth = `word(LENGTH(path:(int32#int32)list)):int64`;;

let HT_MT_PATH_KEEP = prove
 (`!work ws s t. ht_bin_preserve ws s t ==>
    !path. ht_mt_path work path s /\
    (!a. a < LENGTH path ==> ALL (nonoverlapping (ht_match_pair work (word a) 0,4)) ws /\
                             ALL (nonoverlapping (ht_match_pair work (word a) 4,4)) ws)
    ==> ht_mt_path work path t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside] o MATCH_MP HT_BIN_OUTSIDE) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_mt_path;LENGTH;LT_SUC_LE] THEN
  ASM_MESON_TAC[LE_REFL;LT_IMP_LE]);;

let HT_MT_PATH_BOOK = prove
 (`!ctx work path s t. ht_mt_path work path s /\ LENGTH path <= 134217728 /\
    nonoverlapping (ctx,1074069568) (work,1073741824) /\
    ht_bin_preserve [(ctx,1074069568)] s t ==> ht_mt_path work path t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP HT_MT_PATH_KEEP) THEN
  ASM_REWRITE_TAC[ALL] THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `a <= 134217728` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[ht_match_pair;HT_MT_DEPTH;ADD_CLAUSES] THEN
  CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_MT_PATH_PUSH = prove
 (`!work path s t. ht_mt_path work path s /\ LENGTH path < 134217728 /\
    ht_bin_preserve [(ht_match_pair work (word(LENGTH path)) 0,8)] s t
    ==> ht_mt_path work path t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP HT_MT_PATH_KEEP) THEN
  ASM_REWRITE_TAC[ALL] THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `a <= 134217728 /\ LENGTH(path:(int32#int32)list) <= 134217728`
   STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[ht_match_pair;HT_MT_DEPTH;ADD_CLAUSES] THEN
  CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_mt_have = new_definition
 `ht_mt_have K ctx work st mask path b s <=>
    K s /\ ht_mm_mem ctx st mask b s /\ ht_mt_path work path s /\
    LENGTH path <= 134217728 /\ read R10 s = word(LENGTH path)`;;

let ht_mt_at = new_definition
 `ht_mt_at pc K ctx work st mask path b (i:int32) (j:int32) s <=>
    ht_mt_have K ctx work st mask path b s /\ read RIP s = word(pc+3) /\
    read RCX s = word_zx i /\ read R8 s = word_zx j`;;

let ht_mt_done = new_definition
 `ht_mt_done pc K ctx work st mask path b s <=>
    ht_mt_have K ctx work st mask path b s /\ read RIP s = word(pc+167)`;;

let HT_MT_EMPTY_FRAME = prove
 (`!ctx st mask b path work s t. ht_bin_preserve [] s t /\
    ht_mm_mem ctx st mask b s /\ ht_mt_path work path s ==>
    ht_mm_mem ctx st mask b t /\ ht_mt_path work path t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_MM_MEM_KEEP THEN MAP_EVERY EXISTS_TAC [`[]:(int64#num)list`;`s:x86state`];
    FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP HT_MT_PATH_KEEP)] THEN ASM_REWRITE_TAC[ALL]);;

let HT_MT_READ = prove
 (`!pc nodes nt ctx work K s t.
    ht_mt_context pc nodes nt ctx work K /\ K s /\ ht_match_regs s t
    ==> K t /\ ht_bin_preserve [] s t`,
  REWRITE_TAC[ht_mt_context] THEN MESON_TAC[HT_MT_READ_FRAME]);;

let HT_MT_HAVE = prove
 (`!pc nodes nt ctx work K st mask path b s t.
    ht_mt_context pc nodes nt ctx work K /\ ht_mt_have K ctx work st mask path b s /\
    ht_match_regs s t /\ read R10 t = word(LENGTH path)
    ==> ht_mt_have K ctx work st mask path b t`,
  REWRITE_TAC[ht_mt_have] THEN MESON_TAC[HT_MT_EMPTY_FRAME;HT_MT_READ]);;

let HT_MT_POP = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask path b x y s goal.
    ht_mt_done pc K ctx work st mask (CONS (x,y) path) b s /\
    (!t. ht_mt_at pc K ctx work st mask path b x y t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_mt_done;ht_mt_have;ht_mt_path;LENGTH;ADD1;WORD_ADD] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(path:(int32#int32)list) <= 134217728` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`work:int64`;ht_mt_depth;`x:int32`;`y:int32`] HT_MATCH_POP_ONE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[HT_MT_DEPTH];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[WORD_ADD] THEN ASM_MESON_TAC[ht_mt_context];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_MT_READ THEN HT_BIN_HAVE HT_MT_EMPTY_FRAME THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_mt_at;ht_mt_have]);;
