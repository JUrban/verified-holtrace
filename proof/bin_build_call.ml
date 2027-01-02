(* The caller may use separate scratch when servicing a request. The
   builder borrows 24 bytes below its return address. Only the six
   SysV nonvolatile integer registers cross the call boundary. *)
needs "../../proof/bin_build_walk.ml";;

let ht_bb_space = new_definition
 `ht_bb_space pc stack nodes nt ctx ctl work <=>
    ht_bb_layout pc nodes nt ctx ctl work /\
    nonoverlapping (word pc,LENGTH ht_bin_build_mc) (word_sub stack (word 24),24) /\
    ALL (nonoverlapping (word_sub stack (word 24),32)) (ht_bb_zones nodes nt ctx ctl work)`;;

let ht_bb_writes = new_definition
 `ht_bb_writes stack nodes nt ctx ctl work ws =
   CONS (word_sub stack (word 24):int64,24) (APPEND (ht_bb_zones nodes nt ctx ctl work) ws)`;;

let ht_bb_frame = new_definition
 `ht_bb_frame ws e t <=>
    read RBX t = read RBX e /\ read RBP t = read RBP e /\ read R15 t = read R15 e /\
    (!a n. ALL (nonoverlapping (a,n)) ws ==>
       read (memory :> bytes(a,n)) t = read (memory :> bytes(a,n)) e)`;;

let ht_bb_inner = new_definition
 `ht_bb_inner pc stack ra nodes nt ctx ctl work ws e t <=>
    bytes_loaded t (word pc) ht_bin_build_mc /\
    read RDI t = nodes /\ read RSI t = nt /\ read RDX t = ctx /\ read R8 t = ctl /\ read R9 t = work /\
    read RSP t = word_sub stack (word 24) /\ read (memory :> bytes64 stack) t = ra /\
    ht_bb_saved stack (read R12 e) (read R13 e) (read R14 e) t /\
    ht_bb_frame (ht_bb_writes stack nodes nt ctx ctl work ws) e t`;;

let ht_bb_caller = new_definition
 `ht_bb_caller stack nodes nt ctx ctl work ws e =
     ht_bin_preserve (ht_bb_writes stack nodes nt ctx ctl work ws) e`;;

let ht_bb_link = new_definition
 `ht_bb_link pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
            ws e K D E <=>
    ht_bb_space pc stack nodes nt ctx ctl work /\
    K = ht_bb_inner pc stack ra nodes nt ctx ctl work ws e /\
    E = ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
          (ht_bb_caller stack nodes nt ctx ctl work ws e) /\
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D`;;

let HT_BB_FRAME_JOIN = prove
 (`!stack nodes nt ctx ctl work ws e s t.
    ht_bb_frame (ht_bb_writes stack nodes nt ctx ctl work ws) e s /\
    ht_bb_keep (ht_bb_zones nodes nt ctx ctl work) s t ==>
    ht_bb_frame (ht_bb_writes stack nodes nt ctx ctl work ws) e t`,
  REWRITE_TAC[ht_bb_frame;ht_bb_keep;ht_bb_writes;ALL;ALL_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_BB_CONTEXT = prove
 (`!pc stack ra nodes nt ctx ctl work ws e.
    ht_bb_space pc stack nodes nt ctx ctl work ==>
    ht_bb_context pc nodes nt ctx ctl work (ht_bb_inner pc stack ra nodes nt ctx ctl work ws e)`,
  REWRITE_TAC[ht_bb_space;ht_bb_context] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [SIMP_TAC[ht_bb_inner];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_bb_inner] THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_BB_FRAME_JOIN THEN HT_BIN_HAVE HT_BB_LEND THEN HT_BIN_HAVE HT_BB_OUTSIDE THEN
  ht_mt_reg `ht_bb_layout` (ASSUME_TAC o last o CONJUNCTS o REWRITE_RULE[ht_bb_layout]) THEN
  HT_BIN_HAVE HT_BIN_CODE THEN
  ht_mt_reg `ht_bb_keep` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_keep]) THEN
  ht_mt_reg `ht_bin_outside` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bin_outside]) THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (stack,8)) (ht_bb_zones nodes nt ctx ctl work) /\
    ALL (nonoverlapping (word_sub stack (word 8),8)) (ht_bb_zones nodes nt ctx ctl work) /\
    ALL (nonoverlapping (word_sub stack (word 16),8)) (ht_bb_zones nodes nt ctx ctl work) /\
    ALL (nonoverlapping (word_sub stack (word 24),8)) (ht_bb_zones nodes nt ctx ctl work)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ht_bb_zones;ALL]) THEN
    REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    REWRITE_TAC[ht_bb_zones;ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_bb_saved]) THEN
  ASM_SIMP_TAC[ht_bb_saved;bytes_loaded;bytelist;READ_COMPONENT_COMPOSE] THEN
  ASM_MESON_TAC[bytes_loaded;bytelist;READ_COMPONENT_COMPOSE]);;

let ht_bb_enter_frame = new_definition
 `ht_bb_enter_frame stack =
    MAYCHANGE [RIP;RSP;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                 memory :> bytes64 (word_sub stack (word 16));
                 memory :> bytes64 (word_sub stack (word 24))]`;;

let ht_bb_leave_frame = new_definition
 `ht_bb_leave_frame =
    MAYCHANGE [RIP;RSP;R12;R13;R14] ,, MAYCHANGE [events]`;;

let HT_BB_ENTER_KEEP = prove
 (`!stack s t.
    ht_bb_enter_frame stack s t ==>
    read RDI t = read RDI s /\ read RSI t = read RSI s /\ read RDX t = read RDX s /\
    read R8 t = read R8 s /\ read R9 t = read R9 s /\
    ht_bin_preserve [(word_sub stack (word 24),24)] s t`,
  REWRITE_TAC[ht_bb_enter_frame] THEN HT_BIN_PRESERVE_TAC);;

let HT_BB_LEAVE_KEEP = prove
 (`!s t. ht_bb_leave_frame s t ==>
    read RBX t = read RBX s /\ read RBP t = read RBP s /\ read R15 t = read R15 s /\
    read memory t = read memory s`,
  REWRITE_TAC[ht_bb_leave_frame] THEN HT_BIN_PRESERVE_TAC);;

let HT_BB_OUT = prove
 (`!pc stack ra nodes nt ctx ctl work ws e K s t.
    K = ht_bb_inner pc stack ra nodes nt ctx ctl work ws e /\ K s /\
    read R12 t = read R12 e /\ read R13 t = read R13 e /\ read R14 t = read R14 e /\
    ht_bb_leave_frame s t ==> ht_bb_caller stack nodes nt ctx ctl work ws e t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ht_bb_inner;ht_bb_frame;ht_bb_caller;ht_bin_preserve;READ_COMPONENT_COMPOSE] THEN
  REPEAT STRIP_TAC THEN HT_BIN_HAVE HT_BB_LEAVE_KEEP THEN ASM_SIMP_TAC[]);;

let ht_bb_entry = new_definition
 `ht_bb_entry pc stack ra nodes nt ctx ctl work (i:int32) s <=>
    bytes_loaded s (word pc) ht_bin_build_mc /\ read RIP s = word pc /\ read RSP s = stack /\
    read (memory :> bytes64 stack) s = ra /\
    C_ARGUMENTS [nodes;nt;ctx;word_zx i;ctl;work] s`;;

let ht_bb_exit = new_definition
 `ht_bb_exit stack ra r t <=>
    read RIP t = ra /\ read RSP t = word_add stack (word 8) /\ read RAX t = r`;;

let HT_BB_IN = prove
 (`!pc stack ra nodes nt ctx ctl work ws e i s t.
    ht_bb_space pc stack nodes nt ctx ctl work /\
    ht_bb_caller stack nodes nt ctx ctl work ws e s /\
    ht_bb_entry pc stack ra nodes nt ctx ctl work i s /\
    ht_bb_saved stack (read R12 s) (read R13 s) (read R14 s) t /\
    read RSP t = word_sub stack (word 24) /\ ht_bb_enter_frame stack s t
    ==> ht_bb_inner pc stack ra nodes nt ctx ctl work ws e t`,
  REWRITE_TAC[ht_bb_space;ht_bb_caller;ht_bb_entry;C_ARGUMENTS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN HT_BIN_HAVE HT_BB_ENTER_KEEP THEN
  SUBGOAL_THEN `bytes_loaded t (word pc) ht_bin_build_mc` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_BIN_CODE THEN MAP_EVERY EXISTS_TAC
      [`[(word_sub stack (word 24):int64,24)]`;`s:x86state`] THEN ASM_REWRITE_TAC[ALL];ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (stack:int64,8) (word_sub stack (word 24),24)` ASSUME_TAC THENL
   [NONOVERLAPPING_TAC;ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_bin_preserve;ht_bb_writes;ALL;ht_bb_saved]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ASM_SIMP_TAC[ht_bb_inner;ht_bb_saved;ht_bb_writes;ht_bb_frame;ALL;bytes64;READ_COMPONENT_COMPOSE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[bytes64;READ_COMPONENT_COMPOSE]) THEN ASM_SIMP_TAC[]);;
