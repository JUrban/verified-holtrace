(* The same call checks a possible witness of either inclusion. *)
needs "../../proof/scompare_frame.ml";;

let ht_sc_root = new_definition
 `ht_sc_root slots cache nodes a l s <=>
    (nodes:num->ht_local->bool) (val(ht_weave_word slots cache a (read memory s))) l`;;

let ht_sc_match = new_definition
 `ht_sc_match rev il l r <=>
    ht_lreplace (ht_simage il) (if rev:int64 = word 0 then l else r) =
      (if rev = word 0 then r else l)`;;

let ht_sc_load_spec =
 `!pc ctx slots cache a b rev m.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_scompare_mc /\ read RIP s = word(pc+11) /\
          read RBX s = ctx /\ read RBP s = rev /\ read R9 s = a /\ read R10 s = b /\
          read (memory :> bytes64 (word_add ctx (word 120))) s = slots /\
          read (memory :> bytes64 (word_add ctx (word 256))) s = cache /\ read memory s = m)
     (\s. read RIP s = word(pc+60) /\
          read R9 s = ht_weave_word slots cache (if rev = word 0 then a else b) m /\
          read R10 s = ht_weave_word slots cache (if rev = word 0 then b else a) m)
     ht_sc_read_frame`;;

let ht_sc_site_args =
 [`pc:num`;`stack:int64`;`ctx:int64`;`slots:int64`;`cache:int64`;`base:int64`;`masks:int64`;
  `nodes:num->ht_local->bool`;`named:num->term->bool`;`types:num->type->bool`;
  `p:int64`;`il:(term#term)list`];;

let ht_scompare_spec =
 `!pc stack ctx slots cache base masks nodes named types p il a b x y start rev ra l r.
    ensures x86
     (\s. ht_sc_site pc stack ctx slots cache base masks nodes named types p il s /\
          ht_sc_args ctx base masks named p il s /\ ht_sc_cursors a b x y start rev s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          (!t. ht_protected [ht_sc_area stack 49208] s t ==>
              ht_sc_root slots cache nodes a l t /\ ht_sc_root slots cache nodes b r t))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          ht_sc_cursors a b x y start rev s /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_sc_match rev il l r))
     (ht_sc_post stack 49208)`;;

let HT_SC_LOAD = prove
 (ht_sc_load_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let a = ht_weave_operands `a:int64` and b = ht_weave_operands `b:int64` in
  HT_CHAIN_TAC(SPECL ([`pc:num`;`ctx:int64`;`slots:int64`;`cache:int64`;`a:int64`;
      `b:int64`;`rev:int64`] @ flat (map2 (fun x y -> [x;y]) a b)) HT_SC_READ) THENL
   [ASM_REWRITE_TAC[HT_WEAVE_ZX;READ_COMPONENT_COMPOSE] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[HT_WEAVE_WORD] THEN
  DISCH_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[]);;

let HT_SCOMPARE = prove
 (ht_scompare_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  let site = ASSUME `ht_sc_site pc stack ctx slots cache base masks nodes named types p il s` in
  let args = ASSUME `ht_sc_args ctx base masks named p il s` in
  let here h =
    ASSUME_TAC h THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_sc_codes] (MATCH_MP HT_SC_CODES (CONJ site h))) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ht_sc_args] (MATCH_MP HT_SC_ARGS (CONJ h args))) in
  let join c d = MATCH_MP HT_SC_JOIN (CONJ c d) in
  here (SPECL [`stack:int64`;`49208`;`s:x86state`] HT_SC_REFL) THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ht_sc_site;ht_sc_area] site)) THEN
  let saved = [`a:int64`;`b:int64`;`x:int64`;`y:int64`;`start:int64`;`rev:int64`] in
  MP_TAC(SPECL ([`pc:num`;`stack:int64`] @ saved) HT_SC_PUSH) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (here o MATCH_MP HT_SC_PUSH_KEEP)) THEN
  let push = ASSUME `ht_sc_post stack 49208 s u` in
  FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC
    (MATCH_MP (SPEC `u:x86state` th) (CONJUNCT2(REWRITE_RULE[ht_sc_post] push)))) THEN
  UNDISCH_TAC `ht_sc_cursors a b x y start rev u` THEN REWRITE_TAC[ht_sc_cursors] THEN STRIP_TAC THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`ctx:int64`;`slots:int64`;`cache:int64`;`a:int64`;
    `b:int64`;`rev:int64`;`read memory u`] HT_SC_LOAD) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun th ->
    let keep,mem,sp = match CONJUNCTS(MATCH_MP HT_SC_READ_KEEP th) with
      | [a;b;c] -> a,b,c | _ -> failwith "read" in
    ASSUME_TAC sp THEN ASSUME_TAC mem THEN
    here(join push (MATCH_MP (SPECL [`stack:int64`;`49208`] HT_SC_RO) (CONJ keep mem))))) THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`] HT_SC_CALL) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `z:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun th ->
    let post,ids = CONJ_PAIR(MATCH_MP HT_SC_CALL_KEEP th) in
    let win = join (ASSUME `ht_sc_post stack 49208 s v`) post in
    ASSUME_TAC (MATCH_MP HT_SC_CALL_LOW th) THEN STRIP_ASSUME_TAC ids THEN here win THEN
    ASSUME_TAC(MATCH_MP HT_SC_INNER (CONJ site win)))) THEN
  MP_TAC(SPECL [`pc+77`;`base:int64`;`masks:int64`;`nodes:num->ht_local->bool`;
      `named:num->term->bool`;`types:num->type->bool`;`p:int64`;`il:(term#term)list`;
      `ht_visit_area (word_sub stack (word 56))`;`word_sub stack (word 56):int64`;
      `word(pc+65):int64`;
      `ht_weave_word slots cache (if rev:int64 = word 0 then a else b) (read memory u)`;
      `ht_weave_word slots cache (if rev:int64 = word 0 then b else a) (read memory u)`;
      `if rev:int64 = word 0 then l else (r:ht_local)`;
      `if rev:int64 = word 0 then r else (l:ht_local)`] HT_SMATCH_SUBROUTINE) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_sc_root]) THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `q:x86state` THEN
  REWRITE_TAC[GSYM ht_sc_match] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "result"))) (fun th ->
    let low = join (ASSUME `ht_sc_post (word_sub stack (word 48)) 49160 v z`)
      (MATCH_MP HT_SC_RETURN_LOW th) in
    let grow = MATCH_MP (SPECL [`stack:int64`;`49208`;`48`;`49160`] HT_SC_GROW)
        (CONJ (ARITH_RULE `48 + 49160 <= 49208`) low) in
    let full = join (ASSUME `ht_sc_post stack 49208 s v`) grow in
    ASSUME_TAC low THEN here full THEN
    ASSUME_TAC(MATCH_MP HT_SC_RA (CONJ (ARITH_RULE `49208+8 <= 2 EXP 64`) full)))) THEN
  SUBGOAL_THEN `ht_sc_saved stack a b x y start rev q` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_SC_SAVED THEN EXISTS_TAC `v:x86state` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ht_sc_saved stack a b x y start rev u` THEN
    ASM_REWRITE_TAC[ht_sc_saved;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  HT_CHAIN_TAC(SPECL ([`pc:num`;`stack:int64`] @ saved @ [`ra:int64`;`read RAX q`]) HT_SC_POP) THENL
   [ASM_REWRITE_TAC ht_sc_adjust;ALL_TAC] THEN
  X_GEN_TAC `e:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (fun th ->
    ASSUME_TAC(join (ASSUME `ht_sc_post stack 49208 s q`)
      (MATCH_MP (SPECL [`stack:int64`;`49208`] HT_SC_RO) (MATCH_MP HT_SC_POP_KEEP th))))) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ht_sc_cursors a b x y start rev e` THEN REWRITE_TAC[ht_sc_cursors]);;
