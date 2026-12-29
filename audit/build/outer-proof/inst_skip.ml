(* The next handler starts at byte 5990. The return address still
   points to the original driver. *)
needs "../outer-proof/inst_step.ml";;

let ht_i_call = new_definition
 `ht_i_call a xs k pc stack ctx ret s <=>
     read RIP s = word(pc + 5990) /\ read RSP s = word_sub stack (word 8) /\
     read (memory :> bytes64 (word_sub stack (word 8))) s = word(pc+ret) /\
     read RBX s = ctx /\ read RCX s = ctx /\ read RDX s = word k /\
     read RDI s = a /\ read RSI s = word(LENGTH xs) /\ ht_input s a xs`;;

let HT_SQ_FALLTHROUGH = prove
 (`!s t a xs k pc stack ctx ret.
    ht_claim_call a xs k pc stack ctx ret s /\ ht_at_branch s t /\ read RIP t = word(pc+5990)
    ==> ht_i_call a xs k pc stack ctx ret t /\
        (!q rest. ht_tail_span q rest s ==> ht_tail_span q rest t)`,
  REWRITE_TAC[ht_i_call;ht_claim_call;ht_at_branch;ht_tail_span;ht_input;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_I_BYTES = prove
 (`!pool pc stack layout classes areas base cap cells ends room limit code keep a bs st s.
    ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep a bs st s ==>
    bytes_loaded s (word pc) ht_drive_mc /\ bytes_loaded s (word(pc+5422)) ht_sub_mc /\
    bytes_loaded s (word(pc+5990)) ht_claims_mc /\ keep s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_i_state;ht_ready;ht_queue_aux;ht_link_aux;ht_i_aux;
    ht_i_hold;ht_proof_aux;ht_static;ARITH_RULE `(pc+568)+5422=pc+5990`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let ht_i_stable = new_definition
 `ht_i_stable stack state_ok <=>
    !s t. ht_drive_frame stack s t ==>
           !p bs st. state_ok p bs st s ==> state_ok p bs st t`;;

let HT_I_STABLE = prove
 (`!pool pc stack layout classes areas base cap cells ends room limit code ra b x y.
    ht_queue_place layout pc (word_sub stack (word 24)) classes /\
    ht_i_place layout pc stack base cap cells ends room limit code /\ ht_link_place pool layout stack ==>
    ht_i_stable (word_sub stack (word 24))
      (ht_i_state pool pc (word_sub stack (word 24)) layout classes areas base cap cells ends room limit code
         (ht_drive_saved stack ra b x y))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "queue")
    (LABEL_TAC "pending" o MATCH_MP HT_I_LINK_PENDING)) THEN
  W(fun (asl,_) ->
    let queue = assoc "queue" asl and pending = assoc "pending" asl in
    let place = CONJUNCT1(REWRITE_RULE[ht_queue_place] queue) in
    let ctx = mk_icomb(`FST:A#B->A`,mk_var("layout",type_of ht_layout_tm)) in
    let areas = list_mk_comb(`ht_i_areas`,[ctx;`base:int64`;`cap:num`;`areas:(int64#num)list`]) in
    let stable = SPEC areas (MATCH_MP HT_QUEUE_AUX_STABLE
      (CONJ queue (CONJUNCT1(REWRITE_RULE[ht_aux_pending] pending)))) in
    let frame = SPECL [`ra:int64`;`b:int64`;`x:int64`;`y:int64`] (MATCH_MP HT_AUX_FRAME (CONJ place stable)) in
    MP_TAC (MATCH_MP HT_READY_DRIVE (CONJ place frame))) THEN
  REWRITE_TAC[ht_i_stable;ht_i_state] THEN MESON_TAC[]);;

let HT_THROUGH_SQ = prove
 (`!pool pc stack layout classes areas base cap cells ends room limit code keep.
    ht_i_stable stack (ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep) ==>
    !a xs k ret p bs st s post.
      k < 256 /\ ~(k = 83 \/ k = 84) /\
      ht_claim_call a xs k pc stack (FST layout) ret s /\
      ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep p bs st s /\
      (!t. ht_i_call a xs k pc stack (FST layout) ret t /\
           ht_i_state pool pc stack layout classes areas base cap cells ends room limit code keep p bs st t /\
           (!q rest. ht_tail_span q rest s ==> ht_tail_span q rest t)
         ==> eventually x86 post t)
      ==> eventually x86 post s`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "preserve" o REWRITE_RULE[ht_i_stable]) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bound")
    (CONJUNCTS_THEN2 (LABEL_TAC "op") (CONJUNCTS_THEN2 (LABEL_TAC "call")
      (CONJUNCTS_THEN2 (LABEL_TAC "ready") (LABEL_TAC "continue"))))) THEN
  HT_CHAIN_TAC(SPECL [`word k:int64`;`pc+5422`] HT_SUB) THENL
   [USE_THEN "ready" (STRIP_ASSUME_TAC o MATCH_MP HT_I_BYTES) THEN
    USE_THEN "call" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_call]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN
  ASM_SIMP_TAC[HT_SQ_SKIP;ARITH_RULE `(pc+5422)+568 = pc+5990`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rip") (LABEL_TAC "frame")) THEN
  W(fun (asl,_) ->
    STRIP_ASSUME_TAC(MATCH_MP HT_SQ_FALLTHROUGH (CONJ (assoc "call" asl)
      (CONJ (MATCH_MP HT_AT_BRANCH (assoc "frame" asl)) (assoc "rip" asl))))) THEN
  USE_THEN "continue" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "frame" (fun f -> USE_THEN "preserve" (fun h ->
    MATCH_MP_TAC(MATCH_MP h (MATCH_MP
      (REWRITE_RULE[subsumed] (SPEC `stack:int64` HT_DISPATCH_FRAME)) f)))) THEN
  ASM_REWRITE_TAC[]);;
