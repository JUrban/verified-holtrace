(* The untyped dispatch targets. A pair transition points at one of
   three push blocks. No memory writes occur before the depth check. *)
needs "../outer-proof/tstack.ml";;

let ht_tm_go = new_definition
 `ht_tm_go pc k a b s <=>
    read RIP s = word(pc+k) /\ read R9 s = a /\ read R10 s = b`;;

let ht_tm_push = new_definition
 `ht_tm_push pc lhs rhs x y s <=>
    ht_tm_go pc (if rhs then 464 else if lhs then 311 else 239) x y s /\
    read R11 s = x /\ read RAX s = y`;;

let ht_tm_type_spec =
 `!pc tb a b x y d fuel.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tmatch_mc /\ ht_tm_go pc 369 a b s /\
          read R8 s = tb /\ read R14 s = d /\ read RBP s = fuel /\
          read (memory :> bytes64 (ht_key_addr tb a)) s = x /\
          read (memory :> bytes64 (ht_key_addr tb b)) s = y)
     (\s. if fuel = word 0 then read RIP s = word(pc+607)
          else if word_ushr x 62 = word 0 then ht_tm_go pc 551 a b s
          else if word_ushr x 62 = word 1 then ht_tm_go pc 522 a b s
          else if word_ushr y 62 = word 2 /\ val d < 393216 then ht_tm_push pc T T x y s
          else read RIP s = word(pc+607))
     ht_sm_ro`;;

let HT_TM_TYPE = prove
 (ht_tm_type_spec,
  REWRITE_TAC[ht_tm_push;ht_tm_go;ht_sm_ro;SOME_FLAGS;ht_key_addr] THEN REPEAT GEN_TAC THEN
  let done_tac = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TMATCH_EXEC [1] THEN
  ht_tm_branch `fuel:int64 = word 0` 2 THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_TMATCH_EXEC (3--10) THEN
  ht_tm_branch `word_ushr (x:int64) 62 = word 0` 11 THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_TMATCH_EXEC [12] THEN
  ht_tm_branch `word_ushr (x:int64) 62 = word 1` 13 THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_TMATCH_EXEC (14--19) THEN
  ht_tm_branch `word_ushr (y:int64) 62 = word 2` 20 THENL [ALL_TAC;done_tac] THEN
  X86_STEPS_TAC HT_TMATCH_EXEC (21--23) THEN
  ht_tm_branch `val(d:int64) < 393216` 24 THEN done_tac);;

let ht_tm_term_spec =
 `!pc base a b x y d fuel.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tmatch_mc /\ ht_tm_go pc 16 a b s /\
          read RDI s = base /\ read R14 s = d /\ read RBP s = fuel /\
          read (memory :> bytes64 (ht_key_addr base a)) s = x /\
          read (memory :> bytes64 (ht_key_addr base b)) s = y)
     (\s. if fuel = word 0 \/ ~(word_ushr y 62 = word_ushr x 62) then read RIP s = word(pc+607)
          else if word_ushr x 62 = word 2 then
            if val d < 393216 then ht_tm_push pc F F x y s else read RIP s = word(pc+607)
          else if word_ushr x 62 = word 3 then
            if val d < 393216 then ht_tm_push pc T F x y s else read RIP s = word(pc+607)
          else if word_ushr x 62 = word 0 then
            if word_ushr x 31 = word 0 then
              if y = x then read RIP s = word(pc+556) else read RIP s = word(pc+607)
            else if word_ushr y 31 = word 0 then read RIP s = word(pc+607)
            else ht_tm_go pc 140 (word_ushr x 31) (word_ushr y 31) s
          else if word_ushr y 31 = word_ushr x 31 then
            ht_tm_go pc 369 (ht_lo31 x) (ht_lo31 y) s
          else read RIP s = word(pc+607))
     ht_sm_ro`;;

let HT_TM_TERM = prove
 (ht_tm_term_spec,
  REWRITE_TAC[ht_tm_push;ht_tm_go;ht_sm_ro;SOME_FLAGS;ht_key_addr;ht_lo31] THEN REPEAT GEN_TAC THEN
  let done_tac = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  let push n = X86_STEPS_TAC HT_TMATCH_EXEC (n--(n+2)) THEN
     ht_tm_branch `val(d:int64) < 393216` (n+3) THEN done_tac in
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TMATCH_EXEC [1] THEN
  ht_tm_branch `fuel:int64 = word 0` 2 THENL [done_tac;ALL_TAC] THEN
  X86_STEPS_TAC HT_TMATCH_EXEC (3--14) THEN
  ht_tm_branch `word_ushr (y:int64) 62 = word_ushr x 62` 15 THENL [ALL_TAC;done_tac] THEN
  X86_STEPS_TAC HT_TMATCH_EXEC [16] THEN
  ht_tm_branch `word_ushr (x:int64) 62 = word 2` 17 THENL [push 18;ALL_TAC] THEN
  X86_STEPS_TAC HT_TMATCH_EXEC [18] THEN
  ht_tm_branch `word_ushr (x:int64) 62 = word 3` 19 THENL [push 20;ALL_TAC] THEN
  X86_STEPS_TAC HT_TMATCH_EXEC [20] THEN
  ht_tm_branch `word_ushr (x:int64) 62 = word 0` 21 THENL
   [X86_STEPS_TAC HT_TMATCH_EXEC (22--26) THEN
    ht_tm_branch `word_ushr (x:int64) 31 = word 0` 27 THENL
     [X86_STEPS_TAC HT_TMATCH_EXEC [28] THEN
      ht_tm_branch `y:int64 = x` 29 THENL [X86_STEPS_TAC HT_TMATCH_EXEC [30];ALL_TAC] THEN done_tac;
      X86_STEPS_TAC HT_TMATCH_EXEC [28] THEN
      ht_tm_branch `word_ushr (y:int64) 31 = word 0` 29 THEN done_tac];
    X86_STEPS_TAC HT_TMATCH_EXEC (22--26) THEN
    ht_tm_branch `word_ushr (y:int64) 31 = word_ushr x 31` 27 THENL
     [X86_STEPS_TAC HT_TMATCH_EXEC (28--30);ALL_TAC] THEN done_tac]);;

let ht_tm_variable_spec =
 `!pc wire a b x y.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_tmatch_mc /\ ht_tm_go pc 140 a b s /\
          read RSI s = wire /\
          read (memory :> bytes64 (ht_key_addr wire a)) s = x /\
          read (memory :> bytes64 (ht_key_addr wire b)) s = y)
     (\s. if word_ushr x 62 = word 0 /\ word_ushr y 31 = word_ushr x 31 then
            ht_tm_go pc 369 (ht_lo31 x) (ht_lo31 y) s
          else read RIP s = word(pc+607))
     ht_sm_ro`;;

let HT_TM_VARIABLE = prove
 (ht_tm_variable_spec,
  REWRITE_TAC[ht_tm_go;ht_sm_ro;SOME_FLAGS;ht_key_addr;ht_lo31] THEN REPEAT GEN_TAC THEN
  let done_tac = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_TMATCH_EXEC (1--9) THEN
  ht_tm_branch `word_ushr (x:int64) 62 = word 0` 10 THENL [ALL_TAC;done_tac] THEN
  X86_STEPS_TAC HT_TMATCH_EXEC (11--15) THEN
  ht_tm_branch `word_ushr (y:int64) 31 = word_ushr x 31` 16 THENL
   [X86_STEPS_TAC HT_TMATCH_EXEC (17--19);ALL_TAC] THEN done_tac);;
