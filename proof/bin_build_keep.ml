(* The interior borrows R12, R13 and R14. Memory-only invariants
   can still use the ordinary call lemmas by projecting the new
   memory onto the old register file. *)
needs "../../proof/bin_build_write.ml";;

let ht_bb_keep = new_definition
 `ht_bb_keep ws s t <=>
    read RSP t = read RSP s /\ read RDI t = read RDI s /\ read RSI t = read RSI s /\
    read RDX t = read RDX s /\ read R8 t = read R8 s /\ read R9 t = read R9 s /\
    read RBX t = read RBX s /\ read RBP t = read RBP s /\ read R15 t = read R15 s /\
    (!a n. ALL (nonoverlapping (a,n)) ws ==>
       read (memory :> bytes(a,n)) t = read (memory :> bytes(a,n)) s)`;;

let HT_BB_KEEP_JOIN = prove
 (`!ws s t u. ht_bb_keep ws s t /\ ht_bb_keep ws t u ==> ht_bb_keep ws s u`,
  REWRITE_TAC[ht_bb_keep] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_BB_KEEP_MORE = prove
 (`!w v s t. ht_bb_keep w s t /\ (!r. ALL (nonoverlapping r) v ==> ALL (nonoverlapping r) w)
             ==> ht_bb_keep v s t`,
  REWRITE_TAC[ht_bb_keep] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_BB_OUTSIDE = prove
 (`!ws s t. ht_bb_keep ws s t ==> ht_bin_outside ws s t`,
  REWRITE_TAC[ht_bb_keep;ht_bin_outside;bytes32;bytes64;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_BB_LEND = prove
 (`!ws s t. ht_bb_keep ws s t ==>
    ?u. ht_bin_preserve ws s u /\ read memory u = read memory t`,
  REWRITE_TAC[ht_bb_keep;ht_bin_preserve;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `write memory (read memory t) s:x86state` THEN
  REPEAT STRIP_TAC THEN
  CONV_TAC (ONCE_DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV) THEN ASM_SIMP_TAC[]);;

let HT_BB_MEMORY = prove
 (`!s t:x86state. read memory s = read memory t ==>
   (!nodes nt. ht_bin_rows nodes nt s = ht_bin_rows nodes nt t) /\
   (!ctx st mask b. ht_mm_mem ctx st mask b s = ht_mm_mem ctx st mask b t) /\
   (!work path. ht_mt_path work path s = ht_mt_path work path t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!ctx k l. ht_mm_array ctx k l s = ht_mm_array ctx k l t` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN SPEC_TAC(`l:int32 list`,`l:int32 list`) THEN LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[ht_mm_array;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    ASM_REWRITE_TAC[ht_bin_rows;ht_bin_node;READ_COMPONENT_COMPOSE];
    ASM_REWRITE_TAC[ht_mm_mem;ht_mm_cell;READ_COMPONENT_COMPOSE];
    GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_mt_path;READ_COMPONENT_COMPOSE]]);;

let ht_bb_project th =
  let keep = subst [`ht_bb_keep`,`ht_bin_preserve`] (concl th) in
  prove(keep,
    REPEAT GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_BB_LEND THEN HT_BIN_HAVE HT_BB_MEMORY THEN
    MP_TAC (INST [`u:x86state`,`t:x86state`] (SPEC_ALL th)) THEN ASM_REWRITE_TAC[]);;

let HT_BB_GRAPH_KEEP = ht_bb_project HT_BIN_GRAPH_FRAME;;
let HT_BB_BOOK_KEEP = ht_bb_project HT_MM_MEM_KEEP;;
let HT_BB_PATH_KEEP = ht_bb_project HT_MT_PATH_KEEP;;
let HT_BB_PATH_PUSH = ht_bb_project HT_MT_PATH_PUSH;;

let HT_BB_READ_KEEP = prove
 (`!s t. ht_bb_regs s t ==> ht_bb_keep [] s t`,
  REWRITE_TAC[ht_bb_regs;ht_bb_keep] THEN HT_BIN_PRESERVE_TAC);;

let HT_BB_PUSH_KEEP = prove
 (`!work k s t. ht_bb_push work k s t ==> ht_bb_keep [(ht_match_pair work k 0,8)] s t`,
  REWRITE_TAC[ht_bb_push;ht_match_pair;ht_bb_regs;ht_bb_keep] THEN HT_BIN_PRESERVE_TAC);;

let HT_BB_PASS_KEEP = prove
 (`!ctx k s t. ht_bb_pass_frame ctx k s t ==> ht_bb_keep (ht_mm_pass_writes ctx k) s t`,
  REWRITE_TAC[ht_bb_pass_frame;ht_mm_pass_writes;ht_mm_list;ht_bb_regs;ht_bb_keep] THEN HT_BIN_PRESERVE_TAC);;

let HT_BB_WRITE_KEEP = prove
 (`!nodes nt z s t. ht_bb_write nodes nt z s t ==>
    ht_bb_keep [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)] s t`,
  REWRITE_TAC[ht_bb_write;ht_bb_regs;ht_bb_keep] THEN HT_BIN_PRESERVE_TAC);;

let HT_BB_CTL_KEEP = prove
 (`(!ctl s t. ht_bb_depth_frame ctl s t ==> ht_bb_keep [(word_add ctl (word 52),4)] s t) /\
   (!ctl k s t. ht_bb_cursor_frame ctl k s t ==> ht_bb_keep [(word_add ctl (word k),8)] s t) /\
   (!ctl s t. ht_bb_hint_frame ctl s t ==> ht_bb_keep [(word_add ctl (word 40),12)] s t) /\
   (!ctl s t. ht_bb_alloc ctl s t ==> ht_bb_keep [(ctl,8)] s t)`,
  REWRITE_TAC[ht_bb_depth_frame;ht_bb_cursor_frame;ht_bb_hint_frame;ht_bb_alloc;ht_bb_regs;
              ht_bb_keep] THEN REPEAT CONJ_TAC THEN HT_BIN_PRESERVE_TAC);;
