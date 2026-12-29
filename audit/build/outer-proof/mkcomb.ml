(* Verify both applications in a claimed MK_COMB equation. *)
needs "../outer-proof/trans.ml";;

let ht_mkcomb_mc = define_assert_from_elf "ht_mkcomb_mc" "../mkcomb.o"
 ([0x4c;0x89;0xf0;0x48;0xff;0xc8;0x48;0xc1;0xe0;0x04;0x48;0x8b;
   0x04;0x02;0x49;0x89;0xc2;0x49;0xc1;0xea;0x3e;0x49;0x83;0xfa;
   0x02;0x75;0x67;0x89;0xc1;0x81;0xe1;0xff;0xff;0xff;0x7f;0x48;
   0xc1;0xe8;0x1f;0x25;0xff;0xff;0xff;0x7f;0x44;0x8b;0x14;0xae;
   0x44;0x3b;0x14;0x86;0x75;0x4c;0x46;0x8b;0x14;0x86;0x44;0x3b;
   0x14;0x8e;0x75;0x42;0x4c;0x89;0xf8;0x48;0xff;0xc8;0x48;0xc1;
   0xe0;0x04;0x48;0x8b;0x04;0x02;0x49;0x89;0xc2;0x49;0xc1;0xea;
   0x3e;0x49;0x83;0xfa;0x02;0x75;0x27;0x89;0xc1;0x81;0xe1;0xff;
   0xff;0xff;0x7f;0x48;0xc1;0xe8;0x1f;0x25;0xff;0xff;0xff;0x7f;
   0x46;0x8b;0x14;0x9e;0x44;0x3b;0x14;0x86;0x75;0x0c;0x46;0x8b;
   0x14;0x8e;0x44;0x3b;0x14;0x8e;0x75;0x02;0xeb;0x03;0x31;0xc0;
   0xc3]);;

let HT_MKCOMB_EXEC = X86_MK_EXEC_RULE ht_mkcomb_mc;;

let ht_mkcomb_frame = new_definition
 `ht_mkcomb_frame = MAYCHANGE [RIP;RSP;RAX;R10;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let ht_mkcomb_spec =
 `!pc stack ra cache mb a b c d l r u v i j x y f g z w.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_mkcomb_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RSI s = cache /\ read RDX s = mb /\
          read RBP s = a /\ read R11 s = b /\ read R8 s = c /\ read R9 s = d /\
          read R14 s = l /\ read R15 s = r /\
          read (memory :> bytes64 (ht_key_addr mb l)) s = u /\
          read (memory :> bytes64 (ht_key_addr mb r)) s = v /\
          read (memory :> bytes32 (word_add cache (word(4 * val a)))) s = i /\
          read (memory :> bytes32 (word_add cache (word(4 * val b)))) s = j /\
          read (memory :> bytes32 (word_add cache (word(4 * val c)))) s = x /\
          read (memory :> bytes32 (word_add cache (word(4 * val d)))) s = y /\
          read (memory :> bytes32 (word_add cache (word(4 * val(ht_hi31 u))))) s = f /\
          read (memory :> bytes32 (word_add cache (word(4 * val(ht_hi31 v))))) s = g /\
          read (memory :> bytes32 (word_add cache (word(4 * val(ht_lo31 u))))) s = z /\
          read (memory :> bytes32 (word_add cache (word(4 * val(ht_lo31 v))))) s = w)
     (\s. if word_ushr u 62 = word 2 /\ i = f /\ x = z /\
             word_ushr v 62 = word 2 /\ j = g /\ y = w
          then read RIP s = word(pc+133) /\ read RSP s = stack
          else read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     ht_mkcomb_frame`;;

let HT_MKCOMB = prove
 (ht_mkcomb_spec,
  REWRITE_TAC[ht_mkcomb_frame;SOME_FLAGS;ht_key_addr;ht_hi31;ht_lo31] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  let test cond n =
    RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_SUB_EQ_0;VAL_EQ;HT_MERGE_ZX]) THEN
    ASM_CASES_TAC cond THEN
    FIRST_X_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    X86_STEPS_TAC HT_MKCOMB_EXEC [n] THENL
     [ALL_TAC;X86_STEPS_TAC HT_MKCOMB_EXEC [n+1;n+2] THEN ENSURES_FINAL_STATE_TAC THEN
       ASM_REWRITE_TAC[]] in
  X86_STEPS_TAC HT_MKCOMB_EXEC (1--7) THEN test `word_ushr (u:int64) 62 = word 2` 8 THEN
  X86_STEPS_TAC HT_MKCOMB_EXEC (9--14) THEN test `i:int32 = f` 15 THEN
  X86_STEPS_TAC HT_MKCOMB_EXEC [16;17] THEN test `x:int32 = z` 18 THEN
  X86_STEPS_TAC HT_MKCOMB_EXEC (19--25) THEN test `word_ushr (v:int64) 62 = word 2` 26 THEN
  X86_STEPS_TAC HT_MKCOMB_EXEC (27--32) THEN test `j:int32 = g` 33 THEN
  X86_STEPS_TAC HT_MKCOMB_EXEC [34;35] THEN test `y:int32 = w` 36 THEN
  X86_STEPS_TAC HT_MKCOMB_EXEC [37] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let HT_MKCOMB_FRAME = prove
 (`!s t. ht_mkcomb_frame s t ==> read memory t = read memory s /\ ht_claim_regs s t /\
        read RDI t = read RDI s`,
  REWRITE_TAC[ht_mkcomb_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_ALPHA_SAME_TYPE = prove
 (`!x y. ht_wt x /\ ht_wt y /\ ht_localize x [] = ht_localize y [] ==> typeof x = typeof y`,
  REWRITE_TAC[HT_WT;HT_LOCAL_ACONV] THEN MESON_TAC[ACONV_TYPE]);;

let HT_EQUATION_WT = prove
 (`!t x y. ht_wt t /\ t = (x === y) ==> ht_wt x /\ ht_wt y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[equation] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN REWRITE_TAC[ht_wt] THEN MESON_TAC[]);;

let ht_mkcomb_result_spec =
 `!left right p a b c d f g x y.
    ht_wt left /\ ht_wt right /\ ht_wt p /\ typeof p = Bool /\
    left = (a === b) /\ right = (c === d) /\ p = (Comb f x === Comb g y) /\
    ht_localize a [] = ht_localize f [] /\ ht_localize b [] = ht_localize g [] /\
    ht_localize c [] = ht_localize x [] /\ ht_localize d [] = ht_localize y []
    ==> ht_concludes 69 left right p`;;

let HT_MKCOMB_RESULT = prove
 (ht_mkcomb_result_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_concludes;ARITH_EQ] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY EXISTS_TAC [`a:term`;`b:term`;`c:term`;`d:term`] THEN
  SUBGOAL_THEN `ht_wt a /\ ht_wt c /\ ht_wt (Comb f x)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_EQUATION_WT];ALL_TAC] THEN
  UNDISCH_TAC `ht_wt (Comb f x)` THEN REWRITE_TAC[ht_wt] THEN STRIP_TAC THEN
  SUBGOAL_THEN `typeof a = typeof f /\ typeof c = typeof x` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HT_ALPHA_SAME_TYPE];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_wt;HT_IMAGE_EQ;ht_localize;typeof] THEN FIRST_ASSUM ACCEPT_TAC);;

let ht_mkcomb_match_spec =
 `!nb tb mb names types nodes s cache f g id l x y a b key.
    ht_goal_graph nb tb mb names types nodes s /\ ht_encoded nodes cache (read memory s) f g /\
    nodes (val id) l /\ nodes (val (x:int64)) a /\ nodes (val (y:int64)) b /\
    read (memory :> bytes64 (ht_key_addr mb id)) s = key /\ word_ushr key 62 = word 2 /\
    read (bytes32 (word_add cache (word (4*val x)))) (read memory s) =
      read (bytes32 (word_add cache (word (4*val(ht_hi31 key))))) (read memory s) /\
    read (bytes32 (word_add cache (word (4*val y)))) (read memory s) =
      read (bytes32 (word_add cache (word (4*val(ht_lo31 key))))) (read memory s) ==>
    ?u v. l = Comb u v /\ ht_localize a [] = ht_localize u [] /\
          ht_localize b [] = ht_localize v []`;;

let HT_MKCOMB_MATCH = prove
 (ht_mkcomb_match_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`;
      `key:int64`;`l:term`] HT_KEY_APP) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[HT_VIEW_KEY];STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u:term`;`v:term`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN ASM_MESON_TAC[HT_ENCODED_EQ]);;

let ht_mkcomb_check_spec = `ht_sides_check ht_mkcomb_mc 69`;;

let HT_MKCOMB_CHECK = prove
 (ht_mkcomb_check_spec,
  REWRITE_TAC[ht_sides_check;ht_sides;ensures;fst HT_MKCOMB_EXEC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let key i = subst[i,`i:int64`] `read (bytes64 (ht_key_addr mb i)) (m:int64->byte)` in
  let side i = el i ht_sides_regs in
  let u = key (side 4) and v = key (side 5) in
  HT_CHAIN_TAC(SPECL ([`pc:num`;`stack:int64`;`ra:int64`;`cache:int64`;`mb:int64`] @
    ht_sides_regs @ [u;v] @ map ht_side_key (map side [0;1;2;3] @
      map (curry mk_comb `ht_hi31`) [u;v] @ map (curry mk_comb `ht_lo31`) [u;v])) HT_MKCOMB) THENL
   [UNDISCH_TAC `read (memory :> bytes64 stack) s = ra` THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN MESON_TAC[];ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_MKCOMB_FRAME)) THEN
  COND_CASES_TAC THENL
   [STRIP_TAC;STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[ht_claim_regs]] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs] THEN
  DISJ2_TAC THEN
  let match_side i l a b x y =
    MP_TAC(SPECL [`nb:int64`;`tb:int64`;`mb:int64`;`names:num->string->bool`;
      `types:num->type->bool`;`nodes:num->term->bool`;`s:x86state`;`cache:int64`;
      `f:ht_local->int64`;`g:int64->ht_local`;side (4+i);l;side i;side (2+i);a;b;key (side (4+i))]
      HT_MKCOMB_MATCH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE];
      DISCH_THEN(X_CHOOSE_THEN x (X_CHOOSE_THEN y STRIP_ASSUME_TAC))] in
  match_side 0 `l:term` `a:term` `c:term` `u:term` `x:term` THEN
  match_side 1 `r:term` `b:term` `d:term` `v:term` `y:term` THEN
  MATCH_MP_TAC HT_MKCOMB_RESULT THEN MAP_EVERY EXISTS_TAC
    [`a:term`;`b:term`;`c:term`;`d:term`;`u:term`;`v:term`;`x:term`;`y:term`] THEN
  ASM_MESON_TAC[]);;

(* E uses the shared equation prefix and the archive walk. *)


let ht_guardmkcomb_mc = define_assert_from_elf "ht_guardmkcomb_mc" "../guardmkcomb.o"
 ([0x48;0x83;0xbf;0x98;0x00;0x00;0x00;0x45;0x0f;0x85;0xd5;0x03;
   0x00;0x00]);;

let HT_GUARDMKCOMB_EXEC = X86_MK_EXEC_RULE ht_guardmkcomb_mc;;
let HT_MKCOMB_GUARD = prove
 (`ht_guard ht_guardmkcomb_mc 69 981`,ht_guard_tac HT_GUARDMKCOMB_EXEC 69);;

let ht_mkcomb_rule_mc = new_definition
 `ht_mkcomb_rule_mc = APPEND ht_guardmkcomb_mc
     (APPEND (APPEND ht_triple_mc (APPEND ht_equations_mc ht_mkcomb_mc)) ht_sets_mc)`;;

let HT_MKCOMB_VALIDATOR = prove
 (`ht_cached_validator ht_mkcomb_rule_mc 69`,
  REWRITE_TAC[ht_mkcomb_rule_mc] THEN MATCH_MP_TAC HT_GUARD_BINARY THEN
  EXISTS_TAC `981` THEN REWRITE_TAC[HT_MKCOMB_GUARD;ht_binary_tag] THEN
  MATCH_MP_TAC HT_EQUATIONS_CHECK THEN ACCEPT_TAC HT_MKCOMB_CHECK);;

let HT_MKCOMB_SKIP = prove
 (`!t. ~(word t:int64 = word 69) ==> ht_skip_validator ht_mkcomb_rule_mc t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ht_mkcomb_rule_mc] THEN MATCH_MP_TAC HT_GUARD_SKIP THEN
  MAP_EVERY EXISTS_TAC [`69`;`981`] THEN ASM_REWRITE_TAC[HT_MKCOMB_GUARD;LENGTH_APPEND;
    fst HT_TRIPLE_EXEC;HT_EQUATIONS_LENGTH;HT_SETS_LENGTH;fst HT_MKCOMB_EXEC]
  THEN CONV_TAC NUM_REDUCE_CONV);;
