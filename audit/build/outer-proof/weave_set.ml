(* The read-only loop consumes at least one parent on every back edge.
   End pointers stand for empty tails. Keys are not assumed sorted or unique. *)
needs "../outer-proof/weave_step.ml";;

let ht_weave_list = new_recursive_definition list_RECURSION
 `(ht_weave_list slots cache m [] p e <=> p = e) /\
  (ht_weave_list slots cache m (CONS h t) p e <=>
    ~(p = e) /\ ht_weave_word slots cache p m = h /\
    ht_weave_list slots cache m t (word_add p (word 8)) e)`;;

let HT_WEAVE_POP = prove
 (`!xs slots cache m p e a.
    ht_weave_list slots cache m xs p e /\ ht_weave_word slots cache p m = a
    ==> (p = e ==> xs = []) /\
        (~(p = e) ==> xs = CONS a (TL xs) /\
             ht_weave_list slots cache m (TL xs) (word_add p (word 8)) e /\
             LENGTH(TL xs) < LENGTH xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_weave_list;TL;LENGTH;LT] THEN MESON_TAC[]);;

let ht_weave_ok = new_definition
 `ht_weave_ok (x:int64) y xs ys zs <=>
    set_of_list zs = (set_of_list xs DELETE x) UNION (set_of_list ys DELETE y)`;;

let HT_WEAVE_CASES = prove
 (`(!x y xs ys zs. ht_weave_ok x y xs ys zs ==> ht_weave_ok x y (CONS x xs) ys zs) /\
   (!x y xs ys zs. ht_weave_ok x y xs ys zs ==> ht_weave_ok x y xs (CONS y ys) zs) /\
   (!x y xs ys zs a. ~(a = x) /\ ht_weave_ok x y xs ys zs ==>
         ht_weave_ok x y (CONS a xs) ys (CONS a zs)) /\
   (!x y xs ys zs a. ~(a = y) /\ ht_weave_ok x y xs ys zs ==>
         ht_weave_ok x y xs (CONS a ys) (CONS a zs)) /\
   (!x y xs ys zs a. ~(a = x) /\ ~(a = y) /\ ht_weave_ok x y xs ys zs ==>
         ht_weave_ok x y (CONS a xs) (CONS a ys) (CONS a zs)) /\
   (!x y. ht_weave_ok x y [] [] [])`,
  REWRITE_TAC[ht_weave_ok;set_of_list] THEN SET_TAC[]);;

let ht_weave_progress = new_definition
 `ht_weave_progress pc slots cache m x y xs ys zs le re qe s <=>
    read RIP s = word(pc+133) \/
    read RIP s = word(pc+127) /\ ht_weave_ok x y xs ys zs \/
    ?l r q us vs ws. ht_weave_at pc l r q s /\
      ht_weave_list slots cache m us l le /\ ht_weave_list slots cache m vs r re /\
      ht_weave_list slots cache m ws q qe /\
      LENGTH us + LENGTH vs < LENGTH xs + LENGTH ys /\
      (ht_weave_ok x y us vs ws ==> ht_weave_ok x y xs ys zs)`;;

let ht_weave_progress_spec =
 `!pc l le r re q qe slots cache x y m xs ys zs a b c s.
    ht_weave_list slots cache m xs l le /\ ht_weave_list slots cache m ys r re /\
    ht_weave_list slots cache m zs q qe /\
    ht_weave_word slots cache l m = a /\ ht_weave_word slots cache r m = b /\
    ht_weave_word slots cache q m = c /\
    (if ~(l = le) /\ a = x then ht_weave_at pc (word_add l (word 8)) r q s
     else if ~(r = re) /\ b = y then ht_weave_at pc l (word_add r (word 8)) q s
     else if q = qe then read RIP s = (if l = le /\ r = re then word(pc+127) else word(pc+133))
     else if (~(l = le) /\ a = c) \/ (~(r = re) /\ b = c) then
       ht_weave_at pc (if ~(l = le) /\ a = c then word_add l (word 8) else l)
                      (if ~(r = re) /\ b = c then word_add r (word 8) else r)
                      (word_add q (word 8)) s
     else read RIP s = word(pc+133))
    ==> ht_weave_progress pc slots cache m x y xs ys zs le re qe s`;;


let HT_WEAVE_PROGRESS = prove
 (ht_weave_progress_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_weave_progress] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  let pop a =
    FIRST_ASSUM(fun th ->
      let pop = MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_WEAVE_POP) th in
      if not(vfree_in a (concl pop)) then failwith "array" else
      FIRST_ASSUM(fun h -> MP_TAC (CONJUNCT2 (MATCH_MP pop h)))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC (fst(dest_var a))) STRIP_ASSUME_TAC) in
  let tail = `TL:int64 list -> int64 list` in
  let arr = [`xs:int64 list`;`ys:int64 list`;`zs:int64 list`] in
  let step flags n =
    let inc p f = if f then mk_binop `word_add:int64->int64->int64` p `word 8:int64` else p in
    MAP_EVERY pop (map fst (filter snd (zip arr flags))) THEN
    DISJ2_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC (map2 inc [`l:int64`;`r:int64`;`q:int64`] flags @
       map2 (fun p f -> if f then mk_comb(tail,p) else p) arr flags) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    DISCH_TAC THEN
    MAP_EVERY (fun t -> REMOVE_THEN (fst(dest_var t)) SUBST1_TAC)
      (map fst (filter snd (zip arr flags))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (el n (CONJUNCTS HT_WEAVE_CASES)) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[] in
  COND_CASES_TAC THENL
   [DISCH_TAC THEN step [true;false;false] 0;ALL_TAC] THEN
  COND_CASES_TAC THENL
   [DISCH_TAC THEN step [false;true;false] 1;ALL_TAC] THEN
  COND_CASES_TAC THENL
   [COND_CASES_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN DISJ1_TAC THEN
    (let empty = prove (`!slots cache m xs p e. ht_weave_list slots cache m xs p e /\ p = e ==> xs = []`,
      GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ht_weave_list] THEN MESON_TAC[]) in
    MATCH_MP_TAC (MESON[el 5 (CONJUNCTS HT_WEAVE_CASES)]
      `xs = [] /\ ys = [] /\ zs = [] ==> ht_weave_ok x y xs ys zs`) THEN ASM_MESON_TAC[empty]);ALL_TAC] THEN
  ASM_CASES_TAC `~(l:int64 = le) /\ a:int64 = c` THEN
  ASM_CASES_TAC `~(r:int64 = re) /\ b:int64 = c` THEN
  REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [step [true;true;true] 4; step [true;false;true] 2; step [false;true;true] 3;
    ASM_REWRITE_TAC[]]);;

let ht_weave_loop_spec =
 `!n xs ys zs l r q pc le re qe slots cache x y m vec.
    LENGTH xs + LENGTH ys = n /\
    ht_weave_list slots cache m xs l le /\ ht_weave_list slots cache m ys r re /\
    ht_weave_list slots cache m zs q qe ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_weave_mc /\ ht_weave_at pc l r q s /\
          read RCX s = le /\ read R8 s = re /\ read R9 s = qe /\
          read R10 s = slots /\ read R11 s = cache /\ read R15 s = y /\
          read YMM0 s = vec /\ word_zx (word_subword vec (0,128):int128) = (x:int64) /\
          read memory s = m)
     (\s. read RIP s = word(pc+133) \/ read RIP s = word(pc+127) /\ ht_weave_ok x y xs ys zs)
     ht_weave_frame`;;

let HT_WEAVE_LOOP = prove
 (ht_weave_loop_spec,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let heads = [`ht_weave_word slots cache l m`;`ht_weave_word slots cache r m`;
               `ht_weave_word slots cache q m`] in
  let args = [`pc:num`;`l:int64`;`le:int64`;`r:int64`;`re:int64`;`q:int64`;`qe:int64`;
       `slots:int64`;`cache:int64`;`x:int64`;`y:int64`;`m:int64->byte`] in
  MP_TAC(SPECL (args @ [`vec:int256`] @ heads) HT_WEAVE_STEP) THEN
  ANTS_TAC THENL [REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "post") ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_WEAVE_KEEP) THEN
  MP_TAC(SPECL (args @ [`xs:int64 list`;`ys:int64 list`;`zs:int64 list`] @ heads @
    [`t:x86state`]) HT_WEAVE_PROGRESS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ht_weave_progress] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (us:int64 list) + LENGTH (vs:int64 list) < n` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  REMOVE_THEN "ih" (fun ih ->
    FIRST_ASSUM (fun lt -> MP_TAC(SPECL [`us:int64 list`;`vs:int64 list`;`ws:int64 list`;
      `l':int64`;`r':int64`;`q':int64`;`pc:num`;`le:int64`;`re:int64`;`qe:int64`;
      `slots:int64`;`cache:int64`;`x:int64`;`y:int64`;`m:int64->byte`;`vec:int256`]
      (MATCH_MP ih lt)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [UNDISCH_TAC `bytes_loaded s (word pc) ht_weave_mc` THEN
    ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
  (CONJ_TAC THENL
   [ASM_SIMP_TAC[];MATCH_MP_TAC HT_WEAVE_JOIN THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]]));;

let HT_WEAVE_EXIT = prove
 (`!ok pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_weave_mc /\
          read RIP s = word(pc + (if ok then 127 else 133)) /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = if ok then word 1 else word 0)
     ht_merge_return`,
  REWRITE_TAC[FORALL_BOOL_THM;ht_merge_return;SOME_FLAGS] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_WEAVE_EXEC [1;2] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_weave_subroutine_spec =
 `!xs ys zs l r q pc le re qe slots cache x y m stack ra.
    ht_weave_list slots cache m xs l le /\ ht_weave_list slots cache m ys r re /\
    ht_weave_list slots cache m zs q qe ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_weave_mc /\ ht_weave_at pc l r q s /\
          read RCX s = le /\ read R8 s = re /\ read R9 s = qe /\
          read R10 s = slots /\ read R11 s = cache /\ read R15 s = y /\
          word_zx (word_subword (read YMM0 s) (0,128):int128) = (x:int64) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read memory s = m)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_weave_ok x y xs ys zs))
     (\s t. read memory t = read memory s /\ ht_claim_regs s t)`;;

let HT_WEAVE_SUBROUTINE = prove
 (ht_weave_subroutine_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ensures] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`LENGTH(xs:int64 list)+LENGTH(ys:int64 list)`;`xs:int64 list`;`ys:int64 list`;
    `zs:int64 list`;`l:int64`;`r:int64`;`q:int64`;`pc:num`;`le:int64`;`re:int64`;`qe:int64`;
    `slots:int64`;`cache:int64`;`x:int64`;`y:int64`;`m:int64->byte`;`read YMM0 s`] HT_WEAVE_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  let frame = prove
   (`!s t. ht_merge_return s t ==> read memory t = read memory s /\ ht_claim_regs s t`,
    REWRITE_TAC[ht_merge_return;ht_claim_regs] THEN HT_READ_FRAME_TAC) in
  let finish ok =
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_WEAVE_KEEP) THEN
    HT_CHAIN_TAC(SPECL [ok;`pc:num`;`stack:int64`;`ra:int64`] HT_WEAVE_EXIT) THENL
     [UNDISCH_TAC `bytes_loaded s (word pc) ht_weave_mc` THEN
      UNDISCH_TAC `read (memory :> bytes64 stack) s = ra` THEN
      ASM_REWRITE_TAC[bytes_loaded;READ_COMPONENT_COMPOSE] THEN MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP frame)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_claim_regs] in
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THENL [finish `F`;finish `T`]);;
