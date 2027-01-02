(* The nearest hit on either stack must agree on both sides. If the
   scan reaches the bottom, pass both marked IDs to the leaf routine. *)
needs "../../proof/bin_general_stack.ml";;

let HT_GG_SCAN = prove
 (`!pc nodes nt work K.
    ht_gg_context pc nodes nt work K ==>
    !path i j used mask s goal.
    LENGTH path <= 134217728 /\ ht_alpha_path work path s /\ K s /\
    read RIP s = word(pc+230) /\ read R9 s = used /\ read R10 s = mask /\
    read RDX s = word_zx (ht_seek_mark i) /\ read RCX s = word_zx (ht_seek_mark j) /\
    read RAX s = ht_alpha_pos(LENGTH path) /\ val i < 134217728 /\ val j < 134217728 /\
    (!t. K t /\ read memory t = read memory s /\
         (read RIP t = word(pc+252) \/
          read RIP t = word(pc+268) /\ read R9 t = used /\ read R10 t = mask /\
          ht_gg_hit path i j \/
          read RIP t = word(pc+308) /\ read R9 t = used /\ read R10 t = mask /\
          read RDX t = word_zx (ht_seek_mark i) /\ read RCX t = word_zx (ht_seek_mark j) /\
          ht_gg_open path i)
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REWRITE_TAC[ht_gg_context] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[LENGTH;ht_gg_hit;ht_gg_open;ALL;ht_alpha_path;HT_ALPHA_POS] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`ht_seek_mark i`;`ht_seek_mark j`;`mask:int64`;`used:int64`]
      HT_GG_SCAN_EMPTY) THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    GEN_TAC THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_ALPHA_MEM];
    X_GEN_TAC `h:int32#int32#int64` THEN X_GEN_TAC (mk_var("path",ht_alpha_list)) THEN
    DISCH_THEN(LABEL_TAC "ih") THEN
    REWRITE_TAC[ht_alpha_path;HT_ALPHA_POS;LENGTH;ht_gg_hit;ht_gg_open;ALL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `LENGTH(path:(int32#int32#int64)list) <= 134217728` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    MP_TAC (SPECL [`pc:num`;`work:int64`;ht_alpha_depth;
                   `ht_seek_mark i`;`ht_seek_mark j`;`FST(h:int32#int32#int64)`;
                   `FST(SND(h:int32#int32#int64))`;`mask:int64`;`used:int64`] HT_GG_SCAN_ONE) THEN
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
       [ASM_MESON_TAC[HT_ALPHA_PATH_SAME];
        GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_ALPHA_MEM;ht_gg_open]]]]);;

let HT_GG_SCAN_LEAF = prove
 (`!pc nodes nt work K.
    ht_gg_context pc nodes nt work K ==>
    !path mask i j s goal.
    ht_alpha_have K work path mask s /\ read RIP s = word(pc+215) /\
    read RDX s = word_zx i /\ read RCX s = word_zx j /\ val i < 134217728 /\ val j < 134217728 /\
    (!t. K t /\ read RIP t = word(pc+252) ==> eventually x86 goal t) /\
    (!t. ht_alpha_done pc K work path mask t /\ ht_gg_hit path i j ==> eventually x86 goal t) /\
    (!t. ht_alpha_have K work path mask t /\ ht_gg_open path i /\
         read RIP t = word(pc+308) /\ read RDX t = word_zx (ht_seek_mark i) /\
         read RCX t = word_zx (ht_seek_mark j) ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_alpha_have] THEN STRIP_TAC THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`i:int32`;`j:int32`;`mask:int64`;ht_alpha_depth] HT_GG_LEAF) THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_gg_context];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(K:x86state->bool) u /\ ht_alpha_path work path u` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_gg_context;HT_ALPHA_PATH_SAME];ALL_TAC] THEN
  ht_alpha_context_tac HT_GG_SCAN
    [mk_var("path",ht_alpha_list);`i:int32`;`j:int32`;ht_alpha_depth;`mask:int64`;
     `u:x86state`;`goal:x86state->bool`] THEN
  GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[];
    FIRST_X_ASSUM (fun th -> if can (find_term ((=) `ht_alpha_done`)) (concl th)
                             then MATCH_MP_TAC th else failwith "done") THEN
    ASM_REWRITE_TAC[ht_alpha_done;ht_alpha_have] THEN ASM_MESON_TAC[HT_ALPHA_PATH_EQ];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ht_alpha_done;ht_alpha_have] THEN ASM_MESON_TAC[HT_ALPHA_PATH_EQ]]);;

let HT_ALPHA_ROUTE = prove
 (`!pc nodes nt work K.
    ht_gg_context pc nodes nt work K ==>
    !path mask i j u v s goal.
    ht_alpha_in pc K work path mask i j s /\ val i < 134217728 /\ val j < 134217728 /\
    (!r. K r ==> read (memory :> bytes32 (ht_bin_slot nodes i 0)) r = u) /\
    (!r. K r ==> read (memory :> bytes32 (ht_bin_slot nodes j 0)) r = v) /\
    (!t. K t /\ read RIP t = word(pc+252) ==> eventually x86 goal t) /\
    (!t. val u < 1610612736 /\ ht_alpha_done pc K work path mask t /\
         ht_gg_hit path i j ==> eventually x86 goal t) /\
    (!t. val u < 1610612736 /\ ht_alpha_have K work path mask t /\ ht_gg_open path i /\
         read RIP t = word(pc+308) /\ read RDX t = word_zx (ht_seek_mark i) /\
         read RCX t = word_zx (ht_seek_mark j) ==> eventually x86 goal t) /\
    (!t. ~(val u < 1610612736) /\ ht_alpha_agree u v /\ LENGTH path < 134217728 /\
         ht_alpha_branch pc K work path mask i j u v t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ht_alpha_in] THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_GG_K THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`nodes:int64`;`i:int32`;`j:int32`;`u:int32`;`v:int32`;
                           `mask:int64`;ht_alpha_depth] HT_GG_INSPECT) THENL
   [ASM_SIMP_TAC[];ALL_TAC] THEN
  X_GEN_TAC `r:x86state` THEN ASM_SIMP_TAC[HT_ALPHA_DEPTH;
    ARITH_RULE `2*k < 268435456 <=> k < 134217728`] THEN
  ASM_CASES_TAC `val(u:int32) < 1610612736` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN HT_BIN_HAVE HT_GG_HAVE THEN
    ht_alpha_context_tac HT_GG_SCAN_LEAF
     [mk_var("path",ht_alpha_list);`mask:int64`;`i:int32`;`j:int32`;`r:x86state`;
      `goal:x86state->bool`] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC; STRIP_TAC THEN HT_BIN_HAVE HT_GG_K_STEP THEN ASM_MESON_TAC[]] THEN
  STRIP_TAC THEN HT_BIN_HAVE HT_GG_HAVE THEN
  SUBGOAL_THEN `bytes_loaded r (word pc) ht_bin_general_mc` ASSUME_TAC THENL
   [ASM_MESON_TAC[ht_gg_context;ht_alpha_have];ALL_TAC] THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`i:int32`;`j:int32`;`u:int32`;`v:int32`;
    `mask:int64`;ht_alpha_depth] HT_GG_TAG) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN COND_CASES_TAC THEN STRIP_TAC THENL
   [HT_BIN_HAVE HT_GG_HAVE THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_alpha_branch];
    ASM_MESON_TAC[HT_GG_K_STEP;ht_alpha_have]]);;
