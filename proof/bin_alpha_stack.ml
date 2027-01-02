(* The binder scan uses a cursor independent of the stack height. It
   neither pops entries nor modifies the mask to be restored at a pop. *)
needs "../../proof/bin_alpha_path.ml";;

let ht_alpha_context = new_definition
 `ht_alpha_context pc nodes nt work K <=>
    (!s. K s ==>
       bytes_loaded s (word pc) ht_bin_alpha_mc /\
       read RDI s = nodes /\ read RSI s = nt /\ read R8 s = work) /\
    (!s t. K s /\ ht_alpha_regs s t ==> K t) /\
    (!k s t. k < 134217728 /\ K s /\ ht_alpha_push work (ht_alpha_pos k) s t ==> K t) /\
    (!k. k < 134217728 ==>
       nonoverlapping (word pc,LENGTH ht_bin_alpha_mc) (ht_alpha_slot work (ht_alpha_pos k) 0,16) /\
       (!i:int32. val i < 134217728 ==>
          nonoverlapping (ht_bin_slot nodes i 4,4) (ht_alpha_slot work (ht_alpha_pos k) 0,16) /\
          nonoverlapping (ht_bin_slot nodes i 8,8) (ht_alpha_slot work (ht_alpha_pos k) 0,16) /\
          nonoverlapping (ht_bin_index nt i,4) (ht_alpha_slot work (ht_alpha_pos k) 0,16)))`;;

let ht_alpha_have = new_definition
 `ht_alpha_have K work path mask s <=>
    K s /\ ht_alpha_path work path s /\ LENGTH path <= 134217728 /\
    read R9 s = ht_alpha_pos(LENGTH path) /\ read R10 s = mask`;;

let ht_alpha_at = new_definition
 `ht_alpha_at pc K work path mask (i:int32) (j:int32) s <=>
    ht_alpha_have K work path mask s /\ read RIP s = word(pc+6) /\
    read RDX s = word_zx i /\ read RCX s = word_zx j`;;

let ht_alpha_done = new_definition
 `ht_alpha_done pc K work path mask s <=>
    ht_alpha_have K work path mask s /\ read RIP s = word(pc+268)`;;

let HT_ALPHA_HAVE = prove
 (`!pc nodes nt work K path mask s t.
    ht_alpha_context pc nodes nt work K /\
    ht_alpha_have K work path mask s /\ ht_alpha_regs s t /\
    read R9 t = ht_alpha_pos(LENGTH path) /\ read R10 t = mask
    ==> ht_alpha_have K work path mask t`,
  REWRITE_TAC[ht_alpha_context;ht_alpha_have] THEN MESON_TAC[HT_ALPHA_PATH_SAME]);;

let ht_alpha_list = `:(int32#int32#int64)list`;;
let ht_alpha_depth = `ht_alpha_pos (LENGTH(path:(int32#int32#int64)list))`;;

let HT_ALPHA_SCAN = prove
 (`!pc nodes nt work K.
    ht_alpha_context pc nodes nt work K ==>
    !path i j used mask s goal.
    LENGTH path <= 134217728 /\ ht_alpha_path work path s /\ K s /\
    read RIP s = word(pc+230) /\ read R9 s = used /\ read R10 s = mask /\
    read RDX s = word_zx (ht_seek_mark i) /\ read RCX s = word_zx (ht_seek_mark j) /\
    read RAX s = ht_alpha_pos(LENGTH path) /\ val i < 134217728 /\ val j < 134217728 /\
    (!t. K t /\ read memory t = read memory s /\
         (read RIP t = word(pc+252) \/
          read RIP t = word(pc+268) /\ read R9 t = used /\ read R10 t = mask /\
          ht_alpha_scan path i j)
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REWRITE_TAC[ht_alpha_context] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[LENGTH;ht_alpha_scan;ht_alpha_path;HT_ALPHA_POS] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`ht_seek_mark i`;`ht_seek_mark j`;`mask:int64`;`used:int64`]
      HT_ALPHA_SCAN_EMPTY) THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_SIMP_TAC[HT_ALPHA_MARK_EQ] THEN GEN_TAC THEN COND_CASES_TAC THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_ALPHA_MEM];
    X_GEN_TAC `h:int32#int32#int64` THEN X_GEN_TAC (mk_var("path",ht_alpha_list)) THEN
    DISCH_THEN(LABEL_TAC "ih") THEN
    REWRITE_TAC[ht_alpha_path;HT_ALPHA_POS;LENGTH;ht_alpha_scan] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `LENGTH(path:(int32#int32#int64)list) <= 134217728` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    MP_TAC (SPECL [`pc:num`;`work:int64`;ht_alpha_depth;
                   `ht_seek_mark i`;`ht_seek_mark j`;`FST(h:int32#int32#int64)`;
                   `FST(SND(h:int32#int32#int64))`;`mask:int64`;`used:int64`] HT_ALPHA_SCAN_ONE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[HT_ALPHA_DEPTH];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN
    ASM_CASES_TAC `FST(h:int32#int32#int64) = ht_seek_mark i \/ FST(SND h) = ht_seek_mark j` THEN
    ASM_REWRITE_TAC[] THENL
     [COND_CASES_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_ALPHA_MEM];
      STRIP_TAC THEN REMOVE_THEN "ih" (MP_TAC o SPECL
       [`i:int32`;`j:int32`;`used:int64`;`mask:int64`;`u:x86state`;`goal:x86state->bool`]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(K:x86state->bool) u` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[HT_ALPHA_PATH_SAME];ASM_MESON_TAC[HT_ALPHA_MEM]]]]);;

let HT_ALPHA_POP = prove
 (`!pc nodes nt work K.
    ht_alpha_context pc nodes nt work K ==>
    !path a b saved mask s goal.
    ht_alpha_done pc K work (CONS (a,b,saved) path) mask s /\
    (!t. (if bit 31 a then ht_alpha_done pc K work path saved t
          else ht_alpha_at pc K work path mask a b t) ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REWRITE_TAC[ht_alpha_context;ht_alpha_done;ht_alpha_at;ht_alpha_have;
              ht_alpha_path;HT_ALPHA_POS;LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(path:(int32#int32#int64)list) <= 134217728` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`work:int64`;ht_alpha_depth;`a:int32`;`b:int32`;`mask:int64`;
    `read (memory :> bytes64
       (ht_alpha_slot work (ht_alpha_pos (LENGTH(path:(int32#int32#int64)list))) 8)) s`]
    HT_ALPHA_POP_ONE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[HT_ALPHA_DEPTH];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  GEN_TAC THEN ASM_CASES_TAC `bit 31 (a:int32)` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_ALPHA_PATH_SAME]);;

let ht_alpha_context_tac th args =
  FIRST_ASSUM (fun c -> MATCH_MP_TAC(SPECL args (MATCH_MP th c))) THEN
  ASM_REWRITE_TAC[];;

let HT_ALPHA_SCAN_LEAF = prove
 (`!pc nodes nt work K.
    ht_alpha_context pc nodes nt work K ==>
    !path mask i j s goal.
    ht_alpha_have K work path mask s /\ read RIP s = word(pc+215) /\
    read RDX s = word_zx i /\ read RCX s = word_zx j /\ val i < 134217728 /\ val j < 134217728 /\
    (!t. K t /\ read RIP t = word(pc+252) ==> eventually x86 goal t) /\
    (!t. ht_alpha_done pc K work path mask t /\ ht_alpha_scan path i j ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_alpha_have] THEN STRIP_TAC THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`i:int32`;`j:int32`;`mask:int64`;ht_alpha_depth] HT_ALPHA_LEAF) THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_alpha_context];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(K:x86state->bool) u /\ ht_alpha_path work path u` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_alpha_context;HT_ALPHA_PATH_SAME];ALL_TAC] THEN
  ht_alpha_context_tac HT_ALPHA_SCAN
    [mk_var("path",ht_alpha_list);`i:int32`;`j:int32`;ht_alpha_depth;`mask:int64`;
     `u:x86state`;`goal:x86state->bool`] THEN
  GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[];FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ht_alpha_done;ht_alpha_have] THEN ASM_MESON_TAC[HT_ALPHA_PATH_EQ]]);;
