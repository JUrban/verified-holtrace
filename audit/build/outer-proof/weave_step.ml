(* Compose the three paths without assumptions about hypothesis order. *)
needs "../outer-proof/weave.ml";;

let HT_WEAVE_KEEP = prove
 (`!s t. ht_weave_frame s t ==> read memory t = read memory s /\
    read RCX t = read RCX s /\ read R8 t = read R8 s /\ read R9 t = read R9 s /\
    read R10 t = read R10 s /\ read R11 t = read R11 s /\ read RSP t = read RSP s /\
    read YMM0 t = read YMM0 s /\ read RBX t = read RBX s /\ read R15 t = read R15 s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s`,
  REWRITE_TAC[ht_weave_frame] THEN HT_READ_FRAME_TAC);;

let HT_WEAVE_JOIN = prove
 (`!s t u. ht_weave_frame s t /\ ht_weave_frame t u ==> ht_weave_frame s u`,
  SUBGOAL_THEN `ht_weave_frame ,, ht_weave_frame = ht_weave_frame` MP_TAC THENL
   [REWRITE_TAC[ht_weave_frame;SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;
    REWRITE_TAC[seq;FUN_EQ_THM] THEN MESON_TAC[]]);;

let HT_WEAVE_ZX = prove
 (`!w:int32. val (word_zx w:int64) = val w`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN REWRITE_TAC[DIMINDEX_32;DIMINDEX_64] THEN ARITH_TAC);;

let HT_WEAVE_WORD = REWRITE_RULE[WORD_RULE
  `word_add (word_add s (word k)) (word 4):int64 = word_add s (word(k+4))`] ht_weave_word;;

let ht_weave_operands p =
  let i = subst[p,`p:int64`] `read (bytes64 p) (m:int64->byte)` in
  let n = subst[i,`i:int64`] `read (bytes32 (word_add slots (word(8*val (i:int64)+4)))) (m:int64->byte)` in
  [i;n;subst[n,`n:int32`] `read (bytes32 (word_add cache (word(4*val (n:int32))))) (m:int64->byte)`];;

let ht_weave_step_spec =
 `!pc l le r re q qe slots cache x y m vec a b c.
    ht_weave_word slots cache l m = a /\ ht_weave_word slots cache r m = b /\
    ht_weave_word slots cache q m = c ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_weave_mc /\ ht_weave_at pc l r q s /\
          read RCX s = le /\ read R8 s = re /\ read R9 s = qe /\
          read R10 s = slots /\ read R11 s = cache /\ read R15 s = y /\
          read YMM0 s = vec /\ word_zx (word_subword vec (0,128):int128) = (x:int64) /\
          read memory s = m)
     (\s. if ~(l = le) /\ a = x then ht_weave_at pc (word_add l (word 8)) r q s
          else if ~(r = re) /\ b = y then ht_weave_at pc l (word_add r (word 8)) q s
          else if q = qe then read RIP s = (if l = le /\ r = re then word(pc+127) else word(pc+133))
          else if (~(l = le) /\ a = c) \/ (~(r = re) /\ b = c) then
            ht_weave_at pc (if ~(l = le) /\ a = c then word_add l (word 8) else l)
                           (if ~(r = re) /\ b = c then word_add r (word 8) else r)
                           (word_add q (word 8)) s
          else read RIP s = word(pc+133))
     ht_weave_frame`;;


let HT_WEAVE_STEP = prove
 (ht_weave_step_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let tables = [`slots:int64`;`cache:int64`] in
  let use th = HT_CHAIN_TAC(REWRITE_RULE[HT_WEAVE_ZX;GSYM HT_WEAVE_WORD] th) THENL
   [UNDISCH_TAC `bytes_loaded s (word pc) ht_weave_mc` THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] in
  use (SPECL ([`pc:num`;`l:int64`;`le:int64`;`r:int64`;`q:int64`] @ tables @
    [`x:int64`] @ ht_weave_operands `l:int64` @ [`vec:int256`]) HT_WEAVE_LEFT) THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP HT_WEAVE_KEEP th))) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  let lhs = `if l:int64 = le then word_neg (word 1) else a:int64`
  and rhs = `if r:int64 = re then word_neg (word 1) else b:int64` in
  use (SPECL ([`pc:num`;`l:int64`;`r:int64`;`re:int64`;`q:int64`] @ tables @
    [`y:int64`] @ ht_weave_operands `r:int64` @ [lhs]) HT_WEAVE_RIGHT) THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP HT_WEAVE_KEEP th))) THEN
  SUBGOAL_THEN `ht_weave_frame s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_WEAVE_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  use (SPECL ([`pc:num`;`l:int64`;`le:int64`;`r:int64`;`re:int64`;`q:int64`;`qe:int64`] @
    tables @ ht_weave_operands `q:int64` @ [lhs;rhs]) HT_WEAVE_CLAIM) THEN
  X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `~(word_neg (word 1) = (c:int64))` ASSUME_TAC THENL
   [UNDISCH_TAC `ht_weave_word slots cache q m = c` THEN
    REWRITE_TAC[ht_weave_word] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_ACCEPT_TAC (prove (`!k:int32. ~(word_neg (word 1) = (word_zx k:int64))`,
      GEN_TAC THEN MP_TAC(ISPEC `k:int32` VAL_BOUND) THEN REWRITE_TAC[GSYM VAL_EQ;
        HT_WEAVE_ZX;DIMINDEX_32] THEN CONV_TAC WORD_REDUCE_CONV THEN ARITH_TAC));
    ALL_TAC] THEN
  let head = prove
   (`!e (a:int64) c. ~(word_neg (word 1) = c) ==>
       ((if e then word_neg (word 1) else a) = c <=> ~e /\ a = c)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]) in
  ASM_SIMP_TAC[head] THEN DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_WEAVE_JOIN THEN EXISTS_TAC `u:x86state` THEN
  ASM_REWRITE_TAC[]);;
