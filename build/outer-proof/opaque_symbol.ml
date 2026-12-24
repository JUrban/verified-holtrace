(* The table is indexed by the unqualified suffix. The v-name on
   the left of the original equation and the c-name at the use must
   point to exactly the same nonempty suffix in the current graph. *)
needs "../outer-proof/opaque_gate.ml";;

let ht_od_frame = new_definition
 `ht_od_frame = MAYCHANGE [RIP;RAX;RDI;RSI;RSP] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_OD_SAVE = prove
 (`!s t. ht_od_frame s t ==>
    ht_claim_regs s t /\ read R14 t = read R14 s /\ read R15 t = read R15 s /\
    read RBP t = read RBP s /\ read memory t = read memory s`,
  REWRITE_TAC[ht_od_frame;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_od_raw_spec lhs =
  let addrs =
    if lhs then `read RIP s = word(pc+304) /\ read RAX s = packed /\
       read (memory :> bytes64 (ht_key_addr mb (word_ushr packed 32))) s = outer /\
       read (memory :> bytes64 (ht_key_addr mb (ht_hi31 outer))) s = inner /\
       read (memory :> bytes64 (ht_key_addr mb (ht_lo31 inner))) s = k`
    else `read RIP s = word(pc+348) /\ read RAX s = i /\
       read (memory :> bytes64 (ht_key_addr mb i)) s = k` in
  let args = if lhs then [`packed:int64`;`outer:int64`;`inner:int64`] else [`i:int64`] in
  list_mk_forall ([`pc:num`;`ctx:int64`;`stack:int64`;`ra:int64`;`mb:int64`;`nb:int64`] @
     args @ [`k:int64`;`w:int64`],
   ((fun tm -> rand(concl(DEPTH_CONV BETA_CONV tm))) (vsubst [mk_abs(`s:x86state`,addrs),`condition:x86state->bool`]
    `ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\ read RBX s = ctx /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read (memory :> bytes64 (word_add ctx (word 64))) s = mb /\
          read (memory :> bytes64 ctx) s = nb /\
          read (memory :> bytes64 (ht_key_addr nb (word_ushr k 31))) s = w /\ condition s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          read RAX s = word_ushr w 8 /\ read RSI s = ht_lo31 k)
     ht_od_frame`)));;

let ht_od_raw_tac last =
  REWRITE_TAC[ht_od_frame;ht_key_addr;ht_hi31;ht_lo31;SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC (1--last) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;;

let HT_OD_SYMBOL_RAW = prove(ht_od_raw_spec false,ht_od_raw_tac 13);;
let HT_OD_LHS_RAW = prove(ht_od_raw_spec true,ht_od_raw_tac 24);;
