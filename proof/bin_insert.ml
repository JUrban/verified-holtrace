(* The shared constructor extends either live interval. All effects on
   previously live slots are discharged from the x86 frame. *)
needs "../../proof/bin_frame.ml";;

let HT_BIN_INSERT = prove
 (`!pc stack ra nodes nt types x y z tx ty op a b fx fy
     es bits table limit leaf n p g n' p'.
    nonoverlapping (ht_bin_index nt z,4) (ht_bin_slot nodes z 0,16) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bin_apply_mc);(stack,8)]
      [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)] /\
    ht_bin_tables nodes nt /\ ht_bin_fresh 1 n p z n' p' /\
    ht_bin_child n p g z x (g x) /\ ht_bin_child n p g z y (g y) /\
    ht_bin_term es bits table (g x) tx fx /\ ht_bin_term es bits table (g y) ty fy /\
    ht_bin_type_row table tx op a b /\ (op = word 4 ==> val b < limit)
    ==> ensures x86
     (\s. (bytes_loaded s (word pc) ht_bin_apply_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           C_ARGUMENTS [nodes;nt;types;word_zx x;word_zx y;word_zx z] s /\
           read (memory :> bytes32 (ht_bin_index nt x)) s = tx /\
           read (memory :> bytes32 (ht_bin_index nt y)) s = ty /\
           read (memory :> bytes32 (ht_bin_slot types tx 0)) s = op /\
           read (memory :> bytes32 (ht_bin_slot types tx 8)) s = a /\
           read (memory :> bytes32 (ht_bin_slot types tx 12)) s = b /\
           read (memory :> bytes64 (ht_bin_slot nodes x 8)) s = fx /\
           read (memory :> bytes64 (ht_bin_slot nodes y 8)) s = fy) /\
          ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (if op = word 4 /\ a = ty then
             read RAX s = word 1 /\
             ht_bin_graph es bits table limit leaf n' p'
               (ht_bin_add g z (HAppM (g x) (g y))) (ht_bin_rows nodes nt s)
           else read RAX s = word 0))
     (MAYCHANGE [RIP;RSP;RAX;RCX;RDX;R9;R10;R11] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes32 (ht_bin_index nt z)] ,,
      MAYCHANGE [memory :> bytes (ht_bin_slot nodes z 0,16)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let leaf = INST [`(g:int32->ht_plain_tm) x`,`f:ht_plain_tm`;
                   `(g:int32->ht_plain_tm) y`,`t:ht_plain_tm`] (SPEC_ALL HT_BIN_APPLY) in
  MATCH_MP_TAC HT_BIN_UPDATE THEN EXISTS_TAC (lhand (rand (concl leaf))) THEN
  CONJ_TAC THENL [MATCH_MP_TAC leaf THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BIN_GRAPH_ADD THEN
  MAP_EVERY EXISTS_TAC
    [`n:num`;`p:num`;`ht_bin_rows nodes nt s`;`word_or x (word 0x60000000):int32`;
     `y:int32`;`b:int32`;`word_or fx fy:int64`] THEN
  ASM_SIMP_TAC[ht_bin_rows] THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_bin_shape] THEN DISJ2_TAC THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:int32`;`(g:int32->ht_plain_tm) x`;`(g:int32->ht_plain_tm) y`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC (SPECL [`nodes:int64`;`nt:int64`;`z:int32`;`s:x86state`;`t:x86state`;
                   `n:num`;`p:num`;`n':num`;`p':num`] HT_BIN_KEEP_LIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BIN_APPLY_FRAME THEN ASM_REWRITE_TAC[];
      SIMP_TAC[ht_bin_rows]]]);;
