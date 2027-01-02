(* At a visit or pop boundary the current path is fully materialized.
   Arguments carry an ordinary ID, binders carry a marker. *)
needs "../../proof/bin_seek_path.ml";;

let ht_seek_have = new_definition
 `ht_seek_have K work path s <=>
    K s /\ ht_seek_path work path s /\ LENGTH path <= 134217728 /\
    read R10 s = word(LENGTH path)`;;

let ht_seek_at = new_definition
 `ht_seek_at pc K work path (i:int32) s <=>
    ht_seek_have K work path s /\ read RIP s = word(pc+3) /\ read RSI s = word_zx i`;;

let ht_seek_done = new_definition
 `ht_seek_done pc K work path s <=>
    ht_seek_have K work path s /\ read RIP s = word(pc+115)`;;

let HT_SEEK_HAVE = prove
 (`!pc nodes mask skip want work K path s t.
    ht_seek_context pc nodes mask skip want work K /\
    ht_seek_have K work path s /\ ht_seek_regs s t /\ read R10 t = word(LENGTH path)
    ==> ht_seek_have K work path t`,
  REWRITE_TAC[ht_seek_context;ht_seek_have] THEN MESON_TAC[HT_SEEK_PATH_SAME]);;

let HT_SEEK_POP = prove
 (`!pc nodes mask skip want work K.
    ht_seek_context pc nodes mask skip want work K ==>
    !path a s goal.
    ht_seek_done pc K work (CONS a path) s /\
    (!t. (if bit 31 a then ht_seek_done pc K work path t
          else ht_seek_at pc K work path a t) ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REWRITE_TAC[ht_seek_context;ht_seek_done;ht_seek_at;ht_seek_have;
              ht_seek_path;HT_SEEK_SUC;LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(path:int32 list) < 134217728` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`work:int64`;`word(LENGTH(path:int32 list)):int64`;
                 `a:int32`] HT_SEEK_POP_ONE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[HT_SEEK_DEPTH];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN (ASM_ARITH_TAC ORELSE ASM_MESON_TAC[HT_SEEK_PATH_SAME]));;

let HT_SEEK_SAVE = prove
 (`!pc nodes mask skip want work K.
    ht_seek_context pc nodes mask skip want work K ==>
    !path i head arg s goal.
    ht_seek_have K work path s /\ LENGTH path < 134217728 /\
    read RIP s = word(pc+38) /\ read RAX s = word_shl (word_zx i) 4 /\
    read R11 s = word_zx head /\
    read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = arg /\
    (!t. ht_seek_at pc K work (CONS (if bit 31 head then head else arg) path)
                     (if bit 31 head then arg else ht_seek_low head) t
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REWRITE_TAC[ht_seek_context;ht_seek_at;ht_seek_have;ht_seek_path;HT_SEEK_SUC;LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`work:int64`;`i:int32`;
    `head:int32`;`arg:int32`;`word(LENGTH(path:int32 list)):int64`] HT_SEEK_PUSH) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[HT_SEEK_PATH_BELOW;LE_REFL];ASM_ARITH_TAC]);;

let HT_SEEK_CANDIDATE = prove
 (`!pc nodes mask skip want work K.
    ht_seek_context pc nodes mask skip want work K ==>
    !path (i:int32) s goal.
    ht_seek_have K work path s /\
    read RIP s = word(pc+74) /\ read RSI s = word_zx i /\
    (!t. K t /\ read RIP t = word(pc+136) ==> eventually x86 goal t) /\
    (!t. ht_seek_done pc K work path t /\
        (i = skip \/ ~(want = word 0) /\ ~(want = i) \/ MEM (ht_seek_mark i) path)
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_seek_context] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_seek_context`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_seek_have] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_seek_have`)) THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`i:int32`;`skip:int32`;`want:int32`;
    `word(LENGTH(path:int32 list)):int64`] HT_SEEK_LEAF) THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN COND_CASES_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ht_seek_done] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_SEEK_HAVE];ALL_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`nodes:int64`;`mask:int64`;`skip:int32`;
    `want:int32`;`work:int64`;`K:x86state->bool`] HT_SEEK_SCAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
    [`path:int32 list`;`ht_seek_mark i`;`word(LENGTH(path:int32 list)):int64`;
      `u:x86state`;`goal:x86state->bool`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(K:x86state->bool) u /\ ht_seek_path work path u` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_SEEK_PATH_SAME];ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THENL
   [ASM_MESON_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ht_seek_done;ht_seek_have] THEN ASM_MESON_TAC[HT_SEEK_PATH_EQ]]);;

let ht_seek_row = new_definition
 `ht_seek_row nodes (s:x86state) i head arg flags <=>
    read (memory :> bytes32 (ht_bin_slot nodes i 0)) s = head /\
    read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = arg /\
    read (memory :> bytes64 (ht_bin_slot nodes i 8)) s = flags`;;

let ht_seek_context_tac th args =
  FIRST_ASSUM (fun c -> MATCH_MP_TAC(SPECL args (MATCH_MP th c)));;

let HT_SEEK_STEP = prove
 (`!pc nodes mask skip want work K.
    ht_seek_context pc nodes mask skip want work K ==>
    !path i head arg flags s goal.
    ht_seek_at pc K work path i s /\ ht_seek_row nodes s i head arg flags /\
    (!t. K t /\ read RIP t = word(pc+136) ==> eventually x86 goal t) /\
    (!t. ht_seek_done pc K work path t /\
        (word_and flags mask = word 0 \/
         val head < 1610612736 /\
          (i = skip \/ ~(want = word 0) /\ ~(want = i) \/ MEM (ht_seek_mark i) path))
         ==> eventually x86 goal t) /\
    (!t. 1610612736 <= val head /\
         ht_seek_at pc K work (CONS (if bit 31 head then head else arg) path)
                     (if bit 31 head then arg else ht_seek_low head) t
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_seek_at])
    (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_seek_row])
      (CONJUNCTS_THEN2 (LABEL_TAC "found")
       (CONJUNCTS_THEN2 (LABEL_TAC "done") (LABEL_TAC "go"))))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_seek_context] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_seek_context`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_seek_have] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_seek_have`)) THEN
  HT_BIN_CHAIN_TAC (SPECL [`pc:num`;`nodes:int64`;`mask:int64`;`i:int32`;
    `head:int32`;`flags:int64`;`word(LENGTH(path:int32 list)):int64`] HT_SEEK_VISIT) THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) ASSUME_TAC) THEN
  SUBGOAL_THEN `ht_seek_have K work path u` ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_SEEK_HAVE];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [DISCH_TAC THEN USE_THEN "done" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_seek_done];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [STRIP_TAC THEN ht_seek_context_tac HT_SEEK_CANDIDATE
       [`path:int32 list`;`i:int32`;`u:x86state`;`goal:x86state->bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [STRIP_TAC THEN ht_seek_context_tac HT_SEEK_SAVE
      [`path:int32 list`;`i:int32`;`head:int32`;`arg:int32`;
       `u:x86state`;`goal:x86state->bool`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `val(word(LENGTH(path:int32 list)):int64) = LENGTH path`
         (fun th -> ASM_MESON_TAC[th]) THEN
      REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_SEEK_MEM) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];
      GEN_TAC THEN DISCH_TAC THEN USE_THEN "go" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LT]];
    DISCH_TAC THEN USE_THEN "found" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
