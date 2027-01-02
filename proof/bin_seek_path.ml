(* The top of the logical path is the last written dword. The scan
   decrements RAX independently of the depth in R10. A scan may return
   "hidden" only if the matching marker occurs in the searched prefix. *)
needs "../../proof/bin_seek_logic.ml";;

let ht_seek_path = new_recursive_definition list_RECURSION
 `(ht_seek_path work [] (s:x86state) <=> T) /\
  (ht_seek_path work (CONS a path) s <=>
     read (memory :> bytes32 (ht_seek_stack work (word(LENGTH path)))) s = a /\
     ht_seek_path work path s)`;;

let ht_seek_context = new_definition
 `ht_seek_context pc nodes mask (skip:int32) (want:int32) work K <=>
    (!s. K s ==>
       bytes_loaded s (word pc) ht_bin_seek_mc /\
       read RDI s = nodes /\ read RDX s = mask /\ read RCX s = word_zx skip /\
       read R8 s = word_zx want /\ read R9 s = work) /\
    (!s t. K s /\ ht_seek_regs s t ==> K t) /\
    (!j s t. j < 134217728 /\ K s /\
       (ht_seek_regs ,, MAYCHANGE [memory :> bytes32 (ht_seek_stack work (word j))]) s t
       ==> K t) /\
    (!j. j < 134217728 ==>
       nonoverlapping (word pc,LENGTH ht_bin_seek_mc) (ht_seek_stack work (word j),4))`;;

let HT_SEEK_DEPTH = prove
 (`!n. n < 134217728 ==>
    val(word n:int64) = n /\ ~(word_add (word n) (word 1):int64 = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    REWRITE_TAC[GSYM WORD_ADD;GSYM VAL_EQ;VAL_WORD;DIMINDEX_64;MOD_0] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < 134217728 ==> n + 1 < 2 EXP 64`] THEN ARITH_TAC]);;

let HT_SEEK_SUC = prove
 (`!path:(int32)list a. word(LENGTH(CONS a path)):int64 =
                         word_add (word(LENGTH path)) (word 1)`,
  REWRITE_TAC[LENGTH;ADD1;WORD_ADD]);;

let HT_SEEK_MEM = prove
 (`!s t. ht_seek_regs s t ==> read memory t = read memory s`,
  REWRITE_TAC[ht_seek_regs;SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC (LAND_CONV (DEPTH_CONV COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV)) THEN REFL_TAC);;

let HT_SEEK_PATH_SAME = prove
 (`!work path s t. ht_seek_path work path s /\ ht_seek_regs s t
                    ==> ht_seek_path work path t`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_seek_path] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_SEEK_MEM) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];
    ASM_MESON_TAC[]]);;

let HT_SEEK_WRITE = prove
 (`!work k i s t.
    i < k /\ k < 134217728 /\
    (ht_seek_regs ,, MAYCHANGE [memory :> bytes32 (ht_seek_stack work (word k))]) s t ==>
    read (memory :> bytes32 (ht_seek_stack work (word i))) t =
    read (memory :> bytes32 (ht_seek_stack work (word i))) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_seek_regs;SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ASSIGNS_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(word i:int64) = i /\ val(word k:int64) = k` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_X_ASSUM (fun th -> if rand(concl th) = `t:x86state` then SUBST1_TAC (SYM th) else failwith "output") THEN
  ASM_REWRITE_TAC[ht_seek_stack] THEN
  W(fun (asl,_) ->
    let ths = map snd asl in
    CONV_TAC(LAND_CONV(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
      (NONOVERLAPPING_DRIVERS ths,FILTER_CANONIZE_ASSUMPTIONS ths)))) THEN REFL_TAC);;

let HT_SEEK_PATH_BELOW = prove
 (`!work path k s t.
    ht_seek_path work path s /\ LENGTH path <= k /\ k < 134217728 /\
    (ht_seek_regs ,, MAYCHANGE [memory :> bytes32 (ht_seek_stack work (word k))]) s t
    ==> ht_seek_path work path t`,
  GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ht_seek_path;LENGTH] THEN
  MAP_EVERY X_GEN_TAC [`h:int32`;`tail:int32 list`] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC (SPECL [`work:int64`;`k:num`;`LENGTH(tail:int32 list)`;`s:x86state`;`t:x86state`]
      HT_SEEK_WRITE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ASM_MESON_TAC[]];
    ASM_MESON_TAC[ARITH_RULE `SUC n <= k ==> n <= k`]]);;

let HT_SEEK_PATH_EQ = prove
 (`!work path s t. ht_seek_path work path s /\ read memory t = read memory s
                 ==> ht_seek_path work path t`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_seek_path;READ_COMPONENT_COMPOSE] THEN
  ASM_MESON_TAC[]);;

let HT_SEEK_SCAN = prove
 (`!pc nodes mask skip want work K.
    ht_seek_context pc nodes mask skip want work K ==>
    !path m used s goal.
    LENGTH path <= 134217728 /\ ht_seek_path work path s /\ K s /\
    read RIP s = word(pc+101) /\ read R9 s = work /\ read R10 s = used /\
    read R11 s = word_zx m /\ read RAX s = word(LENGTH path) /\
    (!t. K t /\ read memory t = read memory s /\
         (read RIP t = word(pc+136) \/
          read RIP t = word(pc+115) /\ read R10 t = used /\ MEM m path)
         ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REWRITE_TAC[ht_seek_context] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[LENGTH;MEM;ht_seek_path] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    HT_BIN_CHAIN_TAC (SPEC `pc:num` HT_SEEK_SCAN_EMPTY) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_SEEK_MEM];
    MAP_EVERY X_GEN_TAC [`a:int32`;`path:int32 list`] THEN DISCH_THEN(LABEL_TAC "ih") THEN
    REWRITE_TAC[ht_seek_path;HT_SEEK_SUC;LENGTH;MEM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `LENGTH(path:int32 list) < 134217728` ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC] THEN
    MP_TAC (SPECL [`pc:num`;`work:int64`;`word(LENGTH(path:int32 list)):int64`;
                   `m:int32`;`a:int32`;`used:int64`] HT_SEEK_SCAN_ONE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[HT_SEEK_DEPTH];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN ASM_CASES_TAC `(a:int32) = m` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_SEEK_MEM];
      USE_THEN "ih" (MP_TAC o SPECL [`m:int32`;`used:int64`;`u:x86state`;`goal:x86state->bool`]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(K:x86state->bool) u` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC;ASM_MESON_TAC[HT_SEEK_PATH_SAME];ASM_MESON_TAC[];
        ASM_MESON_TAC[HT_SEEK_MEM]]]]);;
