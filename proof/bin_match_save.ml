(* The abstract stack is a list of pending arguments. A full push
   rejects before the address of the next slot is accessed. *)
needs "../../proof/bin_match_path.ml";;

let ht_mt_reg id tac =
  FIRST_ASSUM (tac o check (fun th -> fst(strip_comb(concl th)) = id));;

let ht_mt_unpack =
  ht_mt_reg `ht_mt_have` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_mt_have]) THEN
  ht_mt_reg `ht_mt_context` (fun th ->
    let all = CONJUNCTS(REWRITE_RULE[ht_mt_context] th) in
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP(hd all)) THEN
    MAP_EVERY ASSUME_TAC (tl all));;

let ht_mt_done_tac = REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC;CONJ_TAC]);;

let ht_mt_apply th args =
  FIRST_ASSUM (fun c -> MATCH_MP_TAC(SPECL args (MATCH_MP th c))) THEN ht_mt_done_tac;;

let ht_mt_pre = ht_mt_unpack THEN ASM_SIMP_TAC[];;

let ht_mt_data = [`st:int32`;`mask:int64`;ht_mt_path_arg;`b:ht_match_book`];;
let ht_mt_end = [`s:x86state`;`goal:x86state->bool`];;
let ht_mt_xy = [`x:int32`;`y:int32`];;
let ht_mt_ij = [`i:int32`;`j:int32`];;
let ht_mt_lr = [`l:int32`;`r:int32`];;

let HT_MT_PUSH_HAVE = prove
 (`!pc nodes nt ctx work K st mask path b x y s t.
    ht_mt_context pc nodes nt ctx work K /\
    ht_mt_have K ctx work st mask path b s /\ LENGTH path < 134217728 /\
    ht_match_push work (word(LENGTH path)) s t /\
    read R10 t = word_add (word(LENGTH path)) (word 1) /\
    read (memory :> bytes32 (ht_match_pair work (word(LENGTH path)) 0)) t = x /\
    read (memory :> bytes32 (ht_match_pair work (word(LENGTH path)) 4)) t = y
    ==> ht_mt_have K ctx work st mask (CONS (x,y) path) b t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ht_mt_unpack THEN
  MP_TAC(SPECL [`ctx:int64`;`work:int64`;`LENGTH(path:(int32#int32)list)`] HT_MT_PUSH_FRAME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  HT_BIN_HAVE HT_MT_PATH_PUSH THEN
  ASM_REWRITE_TAC[ht_mt_have;ht_mt_path;LENGTH;GSYM ADD1;GSYM WORD_ADD] THEN
  REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THENL
   [ASM_MESON_TAC[];
    MATCH_MP_TAC HT_MM_MEM_KEEP THEN MAP_EVERY EXISTS_TAC
      [`[(work:int64,1073741824)]`;`s:x86state`] THEN ASM_REWRITE_TAC[ALL]]);;

let HT_MT_PUSH = prove
 (`!pc nodes nt ctx work K.
    ht_mt_context pc nodes nt ctx work K ==>
    !st mask path b i j l r x y s goal.
    ht_mt_have K ctx work st mask path b s /\ read RIP s = word(pc+119) /\
    read R11 s = word_shl (word_zx i) 4 /\ read R8 s = word_shl (word_zx j) 4 /\
    read RCX s = word_zx (l:int32) /\ read RAX s = word_zx (r:int32) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes i 4)) t = x) /\
    (!t. K t ==> read (memory :> bytes32 (ht_bin_slot nodes j 4)) t = y) /\
    val j < 134217728 /\
    (!t. K t /\ read RIP t = word(pc+370) ==> eventually x86 goal t) /\
    (!t. ht_mt_at pc K ctx work st mask (CONS (x,y) path) b l r t ==> eventually x86 goal t)
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_unpack THEN
  ASM_CASES_TAC `LENGTH(path:(int32#int32)list) < 134217728` THENL
   [MP_TAC (SPECL ([`pc:num`;`nodes:int64`;`work:int64`] @ ht_mt_ij @ ht_mt_lr @ ht_mt_xy @
      [ht_mt_depth]) HT_MATCH_APP_PUSH) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
     [ASM_SIMP_TAC[];ASM_SIMP_TAC[HT_MT_DEPTH]] THEN
    GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_MT_PUSH_HAVE THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_mt_at];
    MP_TAC (SPECL [`pc:num`;ht_mt_depth] HT_MATCH_FULL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[HT_MT_DEPTH];DISCH_THEN HT_BIN_CHAIN_TAC] THENL
     [ASM_REWRITE_TAC[];GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_MT_READ THEN
      FIRST_ASSUM (fun th -> MATCH_MP_TAC th THEN ht_mt_done_tac THEN NO_TAC)]]);;
