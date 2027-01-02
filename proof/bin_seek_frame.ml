(* The only mutable memory in a free-variable search is the work area.
   The return also changes RSP. The saved relation is transitive, so it
   can be carried as the invariant K throughout an arbitrary traversal. *)
needs "../../proof/bin_seek_walk.ml";;

let ht_seek_frame = new_definition
 `ht_seek_frame work s t <=>
    read RDI t = read RDI s /\ read RDX t = read RDX s /\
    read RCX t = read RCX s /\ read R8 t = read R8 s /\
    read R9 t = read R9 s /\ read RBX t = read RBX s /\ read RBP t = read RBP s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read R14 t = read R14 s /\ read R15 t = read R15 s /\
    (!a n. nonoverlapping (a,n) (work,536870912) ==>
       read (memory :> bytes(a,n)) t = read (memory :> bytes(a,n)) s)`;;

let ht_seek_saved = new_definition
 `ht_seek_saved work s t <=> read RSP t = read RSP s /\ ht_seek_frame work s t`;;

let HT_SEEK_FRAME_JOIN = prove
 (`!work s t u. ht_seek_frame work s t /\ ht_seek_frame work t u
                 ==> ht_seek_frame work s u`,
  REWRITE_TAC[ht_seek_frame] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_SEEK_SAVED_JOIN = prove
 (`!work s t u. ht_seek_saved work s t /\ ht_seek_saved work t u
                 ==> ht_seek_saved work s u`,
  REWRITE_TAC[ht_seek_saved] THEN MESON_TAC[HT_SEEK_FRAME_JOIN]);;

let HT_SEEK_FRAME_TAC =
  REWRITE_TAC[ht_seek_regs;ht_seek_saved;ht_seek_frame;SOME_FLAGS;MAYCHANGE;SEQ_ID] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT STRIP_TAC THEN
  W(fun (asl,_) ->
    let ths = map snd asl in
    CONV_TAC(LAND_CONV(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
      (NONOVERLAPPING_DRIVERS ths,FILTER_CANONIZE_ASSUMPTIONS ths)))) THEN REFL_TAC;;

let HT_SEEK_START_FRAME = prove
 (`!work s t. (MAYCHANGE [RIP;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
                ==> ht_seek_saved work s t /\ read RSI t = read RSI s`,
  HT_SEEK_FRAME_TAC);;

let HT_SEEK_READ_FRAME = prove
 (`!work s t. ht_seek_regs s t ==> ht_seek_saved work s t`,
  HT_SEEK_FRAME_TAC);;

let HT_SEEK_EXIT_FRAME = prove
 (`!work s t. (MAYCHANGE [RIP;RSP;RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
                ==> ht_seek_frame work s t`,
  HT_SEEK_FRAME_TAC);;

let HT_SEEK_PUSH_FRAME = prove
 (`!work k. k < 134217728 ==> !s t.
    (ht_seek_regs ,, MAYCHANGE [memory :> bytes32 (ht_seek_stack work (word k))]) s t
    ==> ht_seek_saved work s t`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ht_seek_stack;HT_SEEK_DEPTH] THEN HT_SEEK_FRAME_TAC);;

let ht_seek_space = new_definition
 `ht_seek_space pc stack nodes (work:int64) <=>
    ALL (\r. nonoverlapping r (work,536870912))
        [(word pc,LENGTH ht_bin_seek_mc);(stack,8);(nodes,2147483648)]`;;

let HT_SEEK_SPACE = prove
 (`!pc stack nodes work. ht_seek_space pc stack nodes work ==>
     (!j. j < 134217728 ==>
       nonoverlapping (word pc,LENGTH ht_bin_seek_mc) (ht_seek_stack work (word j),4)) /\
     (!i:int32. val i < 134217728 ==>
       nonoverlapping (ht_bin_slot nodes i 0,4) (work,536870912) /\
       nonoverlapping (ht_bin_slot nodes i 4,4) (work,536870912) /\
       nonoverlapping (ht_bin_slot nodes i 8,8) (work,536870912))`,
  REWRITE_TAC[ht_seek_space;ALL;ht_bin_slot;ht_seek_stack;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HT_SEEK_DEPTH] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_SEEK_CONTEXT = prove
 (`!pc stack nodes mask skip want work s.
    ht_seek_space pc stack nodes work /\
    bytes_loaded s (word pc) ht_bin_seek_mc /\ read RDI s = nodes /\
    read RDX s = mask /\ read RCX s = word_zx skip /\ read R8 s = word_zx want /\
    read R9 s = work
    ==> ht_seek_context pc nodes mask skip want work (ht_seek_saved work s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_SEEK_SPACE) THEN
  REWRITE_TAC[ht_seek_context] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:x86state` THEN REWRITE_TAC[ht_seek_saved;ht_seek_frame] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_seek_space;ALL;bytes_loaded;bytelist;
      READ_COMPONENT_COMPOSE]) THEN
    ASM_SIMP_TAC[bytes_loaded;bytelist;READ_COMPONENT_COMPOSE];
    MESON_TAC[HT_SEEK_SAVED_JOIN;HT_SEEK_READ_FRAME];
    MESON_TAC[HT_SEEK_SAVED_JOIN;HT_SEEK_PUSH_FRAME]]);;

let HT_SEEK_STORE = prove
 (`!pc stack nodes work s t bits live g var.
    ht_seek_space pc stack nodes work /\ ht_seek_saved work s t /\
    ht_seek_store nodes bits live g var s /\ (!j. live j ==> val j < 134217728)
    ==> ht_seek_store nodes bits live g var t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT2 o MATCH_MP HT_SEEK_SPACE) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_seek_saved;ht_seek_frame;ht_seek_store;
    ht_seek_row;bytes32;bytes64;READ_COMPONENT_COMPOSE]) THEN
  REWRITE_TAC[ht_seek_store] THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ht_seek_row;bytes32;bytes64;READ_COMPONENT_COMPOSE]);;
