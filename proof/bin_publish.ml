(* The shared publication path. The rule handler must establish a
   derivable step with the advertised conclusion and hypotheses. *)
needs "../../proof/bin_publish_archive.ml";;

let ht_pub_fact = new_definition
 `ht_pub_fact axs es db live g sets l r h ids <=>
    ht_bt_legal live g l r /\ ht_bh_legal live g ids /\ ht_bh_at sets h ids /\
    ht_fast_infer axs es db (ht_bh_forms g ids) (ht_bt_sentence g l r)`;;

let ht_pub_ok = new_definition
 `ht_pub_ok axs es db live g sets l r ids m q ar kt t <=>
    ht_fast_history axs es (ht_pub_db db g ids l r) /\
    ht_bt_archive (ht_pub_db db g ids l r) live g sets (ht_pub_m m ar) (ht_pub_q q ar)
                  (ht_bt_rows kt t)`;;

let HT_BIN_PUBLISH = prove
 (`!pc stack ra kt z ar l r h axs es db live g sets ids m q.
    nonoverlapping (word pc,LENGTH ht_bin_publish_mc) (ht_bin_slot kt z 0,16) /\
    nonoverlapping (stack,8) (ht_bin_slot kt z 0,16) /\
    val z = (if ar = word 0 then m else q) /\ ht_fast_history axs es db /\
    ht_pub_fact axs es db live g sets l r h ids
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_publish_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [kt;word_zx z;word_zx ar;word_zx l;word_zx r;word_zx h] s /\
          ht_bt_archive db live g sets m q (ht_bt_rows kt s))
     (\t. read RIP t = ra /\ read RSP t = word_add stack (word 8) /\
          (read RAX t = word 0 \/ read RAX t = word 1 /\
            ht_pub_ok axs es db live g sets l r ids m q ar kt t))
     (ht_bin_preserve [(ht_bin_slot kt z 0,16)])`,
  REWRITE_TAC[ensures;ht_pub_fact] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_PUB_RAW) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN HT_BIN_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN COND_CASES_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  TRY DISJ2_TAC THEN ht_mt_reg `ht_bt_archive` (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ht_bt_archive]) THEN
  HT_BIN_HAVE HT_PUB_FRESH THEN HT_BIN_HAVE HT_PUB_HISTORY THEN
  HT_BIN_HAVE HT_PUB_INSERT THEN ASM_REWRITE_TAC[ht_pub_ok]);;
