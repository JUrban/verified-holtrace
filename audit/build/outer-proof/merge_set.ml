(* The union postcondition uses only set membership. Neither the order
   nor the distinctness of the arrays is needed for this implication. *)
needs "../outer-proof/merge.ml";;

let ht_keys = new_recursive_definition list_RECURSION
 `(ht_keys [] p m <=> read (bytes32 p) m = word 4294967295) /\
  (ht_keys (CONS h t) p m <=>
     ~(h = word 4294967295) /\ read (bytes32 p) m = h /\
     ht_keys t (word_add p (word 4)) m)`;;

let ht_front = new_recursive_definition list_RECURSION
 `(ht_front [] = word 4294967295:int32) /\
  (ht_front (CONS h t) = h)`;;

let HT_KEYS_FRONT = prove
 (`!xs p m. ht_keys xs p m ==> read (bytes32 p) m = ht_front xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_keys;ht_front] THEN MESON_TAC[]);;

let HT_KEYS_POP = prove
 (`!xs p m. ht_keys xs p m /\ ~(ht_front xs = word 4294967295) ==>
    xs = CONS (ht_front xs) (TL xs) /\ ht_keys (TL xs) (word_add p (word 4)) m /\
    LENGTH (TL xs) < LENGTH xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_keys;ht_front;TL;LENGTH;LT] THEN MESON_TAC[]);;

let HT_KEYS_END = prove
 (`!xs p m. ht_keys xs p m /\ ht_front xs = word 4294967295 ==> xs = []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_keys;ht_front] THEN MESON_TAC[]);;

let ht_union_ok = new_definition
 `ht_union_ok (x:int32) y xs ys zs <=>
    set_of_list zs = (set_of_list xs DELETE x) UNION (set_of_list ys DELETE y)`;;

let HT_UNION_CASES = prove
 (`(!x y xs ys zs. ht_union_ok x y xs ys zs ==> ht_union_ok x y (CONS x xs) ys zs) /\
   (!x y xs ys zs. ht_union_ok x y xs ys zs ==> ht_union_ok x y xs (CONS y ys) zs) /\
   (!x y xs ys zs a. ~(a = x) /\ ht_union_ok x y xs ys zs ==>
         ht_union_ok x y (CONS a xs) ys (CONS a zs)) /\
   (!x y xs ys zs a. ~(a = y) /\ ht_union_ok x y xs ys zs ==>
         ht_union_ok x y xs (CONS a ys) (CONS a zs)) /\
   (!x y xs ys zs a. ~(a = x) /\ ~(a = y) /\ ht_union_ok x y xs ys zs ==>
         ht_union_ok x y (CONS a xs) (CONS a ys) (CONS a zs)) /\
   (!x y. ht_union_ok x y [] [] [])`,
  REWRITE_TAC[ht_union_ok;set_of_list] THEN SET_TAC[]);;

let ht_merge_progress = new_definition
 `ht_merge_progress pc m x y xs ys zs s <=>
    read RIP s = word(pc+62) \/
    read RIP s = word(pc+65) /\ ht_union_ok x y xs ys zs \/
    ?l r q us vs ws. ht_merge_next pc l r q s /\
      ht_keys us l m /\ ht_keys vs r m /\ ht_keys ws q m /\
      LENGTH us + LENGTH vs < LENGTH xs + LENGTH ys /\
      (ht_union_ok x y us vs ws ==> ht_union_ok x y xs ys zs)`;;

let ht_merge_progress_spec =
 `!pc m x y xs ys zs l r q a b c s.
    ht_keys xs l m /\ ht_keys ys r m /\ ht_keys zs q m /\
    ht_front xs = a /\ ht_front ys = b /\ ht_front zs = c /\
    ~(x = word 4294967295) /\ ~(y = word 4294967295) /\
    (if a = x then ht_merge_next pc (word_add l (word 4)) r q s
     else if b = y then ht_merge_next pc l (word_add r (word 4)) q s
     else if ~((if val b < val a then b else a) = c) then read RIP s = word(pc+62)
     else if c = word 4294967295 then read RIP s = word(pc+65)
     else ht_merge_next pc
            (if val b < val a then l else word_add l (word 4))
            (if val a < val b then r else word_add r (word 4))
            (word_add q (word 4)) s)
    ==> ht_merge_progress pc m x y xs ys zs s`;;

let HT_MERGE_PROGRESS = prove
 (ht_merge_progress_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_merge_progress] THEN
  let pop a = FIRST_ASSUM(fun th ->
    let pop = MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_KEYS_POP) th in
    if not(vfree_in a (concl pop)) then failwith "array" else
    MP_TAC pop THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC (fst(dest_var a))) STRIP_ASSUME_TAC)) in
  let tail = `TL:int32 list -> int32 list` in
  let arr = [`xs:int32 list`;`ys:int32 list`;`zs:int32 list`] in
  let step flags n =
    let inc p f = if f then mk_binop `word_add:int64->int64->int64` p `word 4:int64` else p in
    DISJ2_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC (map2 inc [`l:int64`;`r:int64`;`q:int64`] flags @
       map2 (fun p f -> if f then mk_comb(tail,p) else p) arr flags) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    DISCH_TAC THEN
    MAP_EVERY (fun t -> REMOVE_THEN (fst(dest_var t)) SUBST1_TAC)
      (map fst (filter snd (zip arr flags))) THEN
    MATCH_MP_TAC (el n (CONJUNCTS HT_UNION_CASES)) THEN ASM_REWRITE_TAC[] in
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  COND_CASES_TAC THENL
   [DISCH_TAC THEN pop `xs:int32 list` THEN step [true;false;false] 0;ALL_TAC] THEN
  COND_CASES_TAC THENL
   [DISCH_TAC THEN pop `ys:int32 list` THEN step [false;true;false] 1;ALL_TAC] THEN
  ASM_CASES_TAC `(if val(b:int32) < val(a:int32) then b else a) = c` THENL
   [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[] THEN MESON_TAC[]] THEN
  let bound = prove
   (`!a:int32. val a <= val(word 4294967295:int32)`,
    GEN_TAC THEN MP_TAC(ISPEC `a:int32` VAL_BOUND) THEN
    REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN ARITH_TAC) in
  MP_TAC(SPEC `a:int32` bound) THEN MP_TAC(SPEC `b:int32` bound) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `c:int32 = word 4294967295` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `a:int32 = word 4294967295 /\ b:int32 = word 4294967295` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(if val(b:int32) < val(a:int32) then b else a) = c` THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC;
      MAP_EVERY (fun (t,p) ->
        MP_TAC(SPECL [t;p;`m:int64->byte`] HT_KEYS_END) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC)
        [`xs:int32 list`,`l:int64`;`ys:int32 list`,`r:int64`;`zs:int32 list`,`q:int64`] THEN
      REWRITE_TAC[el 5 (CONJUNCTS HT_UNION_CASES)]];
    ALL_TAC] THEN
  pop `zs:int32 list` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(if val(b:int32) < val(a:int32) then b else a) = c` THEN
  ASM_CASES_TAC `val(b:int32) < val(a:int32)` THENL
   [SUBGOAL_THEN `~(val(a:int32) < val(b:int32))` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN DISCH_TAC THEN
    pop `ys:int32 list` THEN step [false;true;true] 3;ALL_TAC] THEN
  ASM_CASES_TAC `val(a:int32) < val(b:int32)` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN DISCH_TAC THEN
    pop `xs:int32 list` THEN step [true;false;true] 2;ALL_TAC] THEN
  SUBGOAL_THEN `b:int32 = a` SUBST_ALL_TAC THENL [REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[LT_REFL] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN DISCH_TAC THEN
  pop `xs:int32 list` THEN pop `ys:int32 list` THEN step [true;true;true] 4);;

let HT_MERGE_KEEP = prove
 (`!s t. ht_merge_frame s t ==> read memory t = read memory s /\
    read RCX t = read RCX s /\ read R8 t = read R8 s /\ read RSP t = read RSP s /\
    read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s`,
  REWRITE_TAC[ht_merge_frame] THEN HT_READ_FRAME_TAC);;

let ht_merge_loop_spec =
 `!n xs ys zs l r q pc x y m.
    LENGTH xs + LENGTH ys = n /\
    ht_keys xs l m /\ ht_keys ys r m /\ ht_keys zs q m /\
    ~(x = word 4294967295) /\ ~(y = word 4294967295)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_merge_mc /\ ht_merge_next pc l r q s /\
          read RCX s = word_zx (x:int32) /\ read R8 s = word_zx (y:int32) /\ read memory s = m)
     (\s. read RIP s = word(pc+62) \/ read RIP s = word(pc+65) /\ ht_union_ok x y xs ys zs)
     ht_merge_frame`;;

let HT_MERGE_JOIN = prove
 (`!s t u. ht_merge_frame s t /\ ht_merge_frame t u ==> ht_merge_frame s u`,
  SUBGOAL_THEN `ht_merge_frame ,, ht_merge_frame = ht_merge_frame` MP_TAC THENL
   [REWRITE_TAC[ht_merge_frame;SOME_FLAGS] THEN MAYCHANGE_IDEMPOT_TAC;
    REWRITE_TAC[seq;FUN_EQ_THM] THEN MESON_TAC[]]);;

let HT_MERGE_LOOP = prove
 (ht_merge_loop_spec,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let heads = [`ht_front xs`;`ht_front ys`;`ht_front zs`] in
  let args = [`pc:num`;`l:int64`;`r:int64`;`q:int64`;`x:int32`;`y:int32`] in
  HT_CHAIN_TAC(SPECL (args @ heads) HT_MERGE_STEP) THENL
   [ASM_SIMP_TAC[READ_COMPONENT_COMPOSE;HT_KEYS_FRONT];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "post") ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_MERGE_KEEP) THEN
  MP_TAC(SPECL ([`pc:num`;`m:int64->byte`;`x:int32`;`y:int32`;`xs:int32 list`;
   `ys:int32 list`;`zs:int32 list`;`l:int64`;`r:int64`;`q:int64`] @ heads @ [`t:x86state`])
   HT_MERGE_PROGRESS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_merge_progress] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (us:int32 list) + LENGTH (vs:int32 list) < n` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  REMOVE_THEN "ih" (fun ih ->
    FIRST_ASSUM (fun lt -> MP_TAC(SPECL [`us:int32 list`;`vs:int32 list`;`ws:int32 list`;
      `l':int64`;`r':int64`;`q':int64`;`pc:num`;`x:int32`;`y:int32`;`m:int64->byte`]
      (MATCH_MP ih lt)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [UNDISCH_TAC `bytes_loaded s (word pc) ht_merge_mc` THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  (CONJ_TAC THENL
   [ASM_SIMP_TAC[];MATCH_MP_TAC HT_MERGE_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]));;

let ht_merge_return = new_definition
 `ht_merge_return =
    MAYCHANGE [RIP;RAX;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_MERGE_EXIT = prove
 (`!ok pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_merge_mc /\
          read RIP s = word(pc + (if ok then 65 else 62)) /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = if ok then word 1 else word 0)
     ht_merge_return`,
  REWRITE_TAC[FORALL_BOOL_THM;ht_merge_return;SOME_FLAGS] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_MERGE_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_merge_subroutine_spec =
 `!xs ys zs l r q pc x y stack ra m.
    ht_keys xs l m /\ ht_keys ys r m /\ ht_keys zs q m /\
    ~(x = word 4294967295) /\ ~(y = word 4294967295)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_merge_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [l;r;q;word_zx (x:int32);word_zx (y:int32)] s /\ read memory s = m)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_union_ok x y xs ys zs))
     (ht_merge_frame ,, ht_merge_return)`;;

let HT_MERGE_SUBROUTINE = prove
 (ht_merge_subroutine_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures;C_ARGUMENTS] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`LENGTH(xs:int32 list)+LENGTH(ys:int32 list)`;`xs:int32 list`;`ys:int32 list`;
    `zs:int32 list`;`l:int64`;`r:int64`;`q:int64`;`pc:num`;`x:int32`;`y:int32`;
    `m:int64->byte`] HT_MERGE_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_merge_next];ALL_TAC] THEN
  let finish ok =
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_MERGE_KEEP) THEN
    HT_CHAIN_TAC(SPECL [ok;`pc:num`;`stack:int64`;`ra:int64`] HT_MERGE_EXIT) THENL
     [UNDISCH_TAC `bytes_loaded s (word pc) ht_merge_mc` THEN
      UNDISCH_TAC `read (memory :> bytes64 stack) s = ra` THEN
      REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    ASM_REWRITE_TAC[seq] THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] in
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THENL [finish `F`;finish `T`]);;

let ht_omit = new_recursive_definition option_RECURSION
 `(ht_omit NONE (s:ht_local->bool) = s) /\
  (ht_omit (SOME p) s = s DELETE p)`;;

let ht_indexed_hyps = new_definition
 `ht_indexed_hyps (f:int32->ht_local) xs a <=>
     IMAGE f (set_of_list xs) = ht_image a`;;

let HT_MERGE_IMAGE = prove
 (`!drop x xs f a. ht_indexed_hyps f xs a /\
    (!u. MEM u xs ==> (u = x <=> drop = SOME (f u))) ==>
      IMAGE f (set_of_list xs DELETE x) = ht_omit drop (ht_image a)`,
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[ht_omit;ht_indexed_hyps;
    option_INJ;option_DISTINCT;GSYM IN_SET_OF_LIST] THEN SET_TAC[]);;

let HT_MERGE_CLAIM = prove
 (`!x y xs ys zs f a b k q p d e.
    ht_union_ok x y xs ys zs /\
    ht_indexed_hyps f xs a /\ ht_indexed_hyps f ys b /\ ht_indexed_hyps f zs k /\
    (!u. MEM u xs ==> (u = x <=> d = SOME (f u))) /\
    (!u. MEM u ys ==> (u = y <=> e = SOME (f u))) /\
    ALL (\t. ht_wt t /\ typeof t = Bool) (CONS q k) /\
    PAIRWISE (\u v. ~(u = v)) (ht_local_list k) /\ p = ht_localize q [] ==>
    ht_emit_claim k q (ht_omit d (ht_image a) UNION ht_omit e (ht_image b)) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_union_ok] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:ht_local option`;`x:int32`;`xs:int32 list`;`f:int32->ht_local`;
                `a:term list`] HT_MERGE_IMAGE) THEN
  MP_TAC(SPECL [`e:ht_local option`;`y:int32`;`ys:int32 list`;`f:int32->ht_local`;
                `b:term list`] HT_MERGE_IMAGE) THEN
  ASM_REWRITE_TAC[ht_emit_claim] THEN
  UNDISCH_TAC `ht_indexed_hyps f zs k` THEN ASM_REWRITE_TAC[ht_indexed_hyps;IMAGE_UNION] THEN
  MESON_TAC[]);;
