(* The external contents are the code, return address, input bytes,
   proposed names and word vectors, and zeros at fresh table heads.
   There is no condition on the old 512-byte context. *)
needs "../../proof/reserve_code.ml";;

let ht_reserve_layout = new_definition
 `ht_reserve_layout ctx (cap:num) =
    (ctx,ht_reserve_region ctx 1,0xffffff,ht_reserve_region ctx 2,
     ht_reserve_region ctx 4,0xffffff,ht_reserve_region ctx 5,
     ht_reserve_region ctx 18,2 EXP 29,ht_reserve_region ctx 8,cap,
     ht_reserve_region ctx 16,ht_reserve_region ctx 22,2 EXP 29)`;;

let ht_reserve_pool = new_definition
 `ht_reserve_pool ctx (cap:num) =
    (word_add ctx (word 216),cap,ht_reserve_region ctx 35,ht_reserve_region ctx 43,
     ht_reserve_region ctx 45,ht_reserve_region ctx 47,ht_reserve_region ctx 8,cap)`;;

let ht_reserve_empty = new_definition
 `ht_reserve_empty pc stack ra a bs ctx ptr ws root pins axs vr vectors s <=>
    bytes_loaded s (word_sub (word pc) (word 515)) ht_start_data /\
    bytes_loaded s (word pc) ht_startup_mc /\
    bytes_loaded s (word(pc+125)) (ht_typed_program ht_ten_tail) /\
    read (memory :> bytes64 stack) s = ra /\
    ht_input s a bs /\ ht_pins root pins s /\
    ht_ex_words ptr ws s /\
    (!k. k < 3 ==> ht_ex_words (FST(axs k)) (SND(axs k)) s) /\
    ht_td_vectors vr vectors s /\
    ht_clear_heads (ht_reserve_region ctx 2) s /\
    ht_start_tail (ht_reserve_region ctx 5) s /\
    ht_clear_heads (ht_reserve_region ctx 16) s /\
    read (memory :> bytes64 (ht_reserve_region ctx 30)) s = word 0 /\
    ht_clear_heads (ht_reserve_region ctx 43) s /\
    ht_clear_heads (ht_reserve_region ctx 54) s /\
    (!j. j <= 0xffffff ==>
         read (memory :> bytes64 (ht_cell (ht_reserve_region ctx 57) j)) s = word 0)`;;

let ht_reserve_space = new_definition
 `ht_reserve_space pc stack a bs ctx cap ptr ws root pins axs vr vectors <=>
    ht_scale_layout a bs pc stack
    (ht_reserve_layout ctx cap) (ht_reserve_region ctx 26) (ht_reserve_region ctx 30)
    (2 EXP 29) (2 EXP 29) (ht_reserve_pool ctx cap) (ht_reserve_region ctx 49) (2 EXP 29)
    (ht_reserve_region ctx 53) 0xffffff (ht_reserve_region ctx 54) (ht_reserve_region ctx 56)
    ptr ws (ht_reserve_region ctx 59) (ht_reserve_region ctx 60) (2 EXP 20) root pins
    axs (ht_reserve_region ctx 57) 0xffffff vr vectors (ht_reserve_region ctx 4) (ht_reserve_region ctx 5)`;;

let ht_reserve_store = new_definition
 `ht_reserve_store pc stack ra a bs ctx cap ptr ws root pins axs vr vectors s <=>
    ht_scale_store a bs pc stack
    (ht_reserve_layout ctx cap) (ht_reserve_region ctx 26) (ht_reserve_region ctx 30)
    (2 EXP 29) (2 EXP 29) (ht_reserve_pool ctx cap) (ht_reserve_region ctx 49) (2 EXP 29)
    (ht_reserve_region ctx 53) 0xffffff (ht_reserve_region ctx 54) (ht_reserve_region ctx 56)
    ra ptr ws (ht_reserve_region ctx 59) (ht_reserve_region ctx 60) (2 EXP 20) root pins
    axs (ht_reserve_region ctx 57) 0xffffff vr vectors (ht_reserve_region ctx 4) (ht_reserve_region ctx 5) s`;;

let HT_RESERVE_STORE = prove
 (`!pc stack ra a bs ctx cap ptr ws root pins axs vr vectors s.
    ht_reserve_empty pc stack ra a bs ctx ptr ws root pins axs vr vectors s /\
    ht_reserve_fields ctx cap ptr ws root pins axs vr vectors s ==>
    ht_reserve_store pc stack ra a bs ctx cap ptr ws root pins axs vr vectors s /\
    ht_sg_goal ctx ptr ws s /\ ht_xa_views ctx axs s /\ ht_td_vectors vr vectors s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_reserve_empty;ht_reserve_fields] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_reserve_store;ht_scale_store;ht_reserve_layout;ht_reserve_pool;FST;
    ht_start_blank;ht_ev_blank;ht_label_fields;ht_name_fields;ht_term_fields;
    ht_projection_blank;ht_scale_buffers;ht_scale_catalog;ht_sg_goal;ht_an_cursor;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[ht_xa_views;ht_sg_goal] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `k = 0 \/ k = 1 \/ k = 2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC;ALL_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[ARITH]);;

let HT_RESERVE_SAME = prove
 (`!ctx cap ptr ws root (pins:A list) axs vr vectors u v.
    read memory v = read memory u /\ ht_reserve_fields ctx cap ptr ws root pins axs vr vectors u
    ==> ht_reserve_fields ctx cap ptr ws root pins axs vr vectors v`,
  REWRITE_TAC[ht_reserve_fields;READ_COMPONENT_COMPOSE] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ACCEPT_TAC));;

let HT_RESERVE_BACK = prove
 (`!gs extra src qs plan code a bs ip r ra ctx cap ptr ws root pins axs vr vectors v.
    ht_echo_ready gs bs extra ws axs vectors code src qs plan /\
    ht_scale_next ip r a (APPEND bs extra) ctx code v /\
    ht_reserve_space (ip+579) (word(r+24)) a (APPEND bs extra) ctx cap ptr ws root pins axs vr vectors /\
    ht_reserve_store (ip+579) (word(r+24)) ra a (APPEND bs extra) ctx cap ptr ws root pins axs vr vectors v
    ==> eventually x86 (ht_echo_return r ra gs bs) v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_reserve_space;ht_reserve_store] THEN
  DISCH_THEN (fun th ->
    match CONJUNCTS th with
    | [ready;next;space;store] ->
        let back = REWRITE_RULE[IMP_CONJ] HT_ECHO_BACK in
        let eq = prove (`FST (ht_reserve_layout ctx cap) = ctx`,REWRITE_TAC[ht_reserve_layout;FST]) in
        let next' = GEN_REWRITE_RULE (RATOR_CONV o RATOR_CONV o RAND_CONV) [GSYM eq] next in
        ACCEPT_TAC(MATCH_MP (MATCH_MP (MATCH_MP (MATCH_MP back ready) next') space) store)
    | _ -> failwith "reserve backend premises"));;
