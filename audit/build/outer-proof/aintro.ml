(* The first 805 bytes on the A path. After the archive check and
   descriptor loop, compare the actual type of the predicate. *)
needs "../outer-proof/apred.ml";;
needs "../outer-proof/dframe.ml";;

let ht_aintro_mc = define_assert_from_elf "ht_aintro_mc" "../aintro.o"
 ([0xe8;0x6c;0x00;0x00;0x00;0x48;0x85;0xc0;0x74;0x66;0x49;0x89;0xc4]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_apred_mc)))
  @ [0xc3]
  @ map (dest_small_numeral o rand) (dest_list(rhs(concl ht_aread_mc))));;

let HT_AINTRO_EXEC = X86_MK_EXEC_RULE ht_aintro_mc;;
let HT_AI_READ_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_aintro_mc ht_aread_mc 113;;
let HT_AI_PRED_BYTES = BYTES_LOADED_SUBPROGRAM_RULE ht_aintro_mc ht_apred_mc 13;;

let ht_ai_entry = new_definition
 `ht_ai_entry pc stack ra a bs tbl ctx buf k nt nm nth s <=>
    bytes_loaded s (word pc) ht_aintro_mc /\ read RIP s = word pc /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = ctx /\ read R13 s = buf /\ read RCX s = word k /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\
    read (memory :> bytes64 (word_add ctx (word 104))) s = word nt /\
    read (memory :> bytes64 (word_add ctx (word 128))) s = word nm /\
    read (memory :> bytes64 (word_add ctx (word 176))) s = word nth /\
    read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
    ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s`;;

let ht_ai_writes = new_definition
 `ht_ai_writes stack buf k = [(word_sub stack (word 96):int64,96);(buf:int64,16*k)]`;;

let ht_ai_room = new_definition
 `ht_ai_room pc stack a bs tbl ctx buf k <=>
    LENGTH (bs:byte list) < 2 EXP 64 - 1 /\ k <= 2 EXP 60 /\
    ALL (nonoverlapping (word_sub stack (word 96):int64,96))
      [(word pc:int64,805);(a:int64,LENGTH bs);(tbl,512);(ctx,216)] /\
    ALL (nonoverlapping (buf:int64,16*k))
      [(word pc,805);(a,LENGTH bs);(word_sub stack (word 96),104)]`;;

let HT_AI_ROOM = prove
 (`!pc stack a bs tbl ctx buf k. ht_ai_room pc stack a bs tbl ctx buf k ==>
    ht_ar_room (pc+113) (word_sub stack (word 8)) a bs tbl ctx buf k /\
    ALL (nonoverlapping (word pc,805)) (ht_ai_writes stack buf k) /\
    ALL (nonoverlapping (stack,8)) (ht_ai_writes stack buf k) /\
    nonoverlapping (word_sub stack (word 8),8) (word(pc+13),99)`,
  REWRITE_TAC[ht_ai_room;ht_ar_room;ht_ai_writes;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_ai_start_spec =
 `!pc stack ra a bs tbl ctx buf k nt nm nth.
    ht_ai_room pc stack a bs tbl ctx buf k ==>
    ensures x86
     (\s. ht_ai_entry pc stack ra a bs tbl ctx buf k nt nm nth s)
     (\s. ht_ar_entry (pc+113) (word_sub stack (word 8)) (word(pc+5))
                       a bs tbl ctx buf k nt nm nth s)
     (ht_chn_push stack)`;;

let HT_AI_START = prove
 (ht_ai_start_spec,
  REWRITE_TAC[ht_ai_entry;ht_ar_entry;ht_ai_room;ht_chn_push;ALL;
              ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_AINTRO_EXEC [1] THEN ENSURES_FINAL_STATE_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AI_READ_BYTES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let ht_ai_change = new_definition
 `ht_ai_change = MAYCHANGE [RIP;RSP;R12] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_AI_KEEP = prove
 (`!s t. ht_ai_change s t ==> read memory t = read memory s /\ read RBX t = read RBX s /\
    read RBP t = read RBP s /\ read R13 t = read R13 s /\ read R14 t = read R14 s`,
  REWRITE_TAC[ht_ai_change] THEN HT_READ_FRAME_TAC);;

let HT_AI_FAIL = prove
 (`!pc stack ra. ensures x86
     (\s. bytes_loaded s (word pc) ht_aintro_mc /\ read RIP s = word(pc+5) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RAX s = word 0)
     (\s. ht_tyr_bad stack ra s)
     ht_ai_change`,
  REWRITE_TAC[ht_ai_change;SOME_FLAGS;ht_tyr_bad] THEN REPEAT GEN_TAC THEN
  X86_SIM_TAC HT_AINTRO_EXEC [1;2;3]);;

let HT_AI_NEXT = prove
 (`!pc stack ra n. ~(n = word 0) ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_aintro_mc /\ read RIP s = word(pc+5) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read RAX s = n)
     (\s. bytes_loaded s (word(pc+13)) ht_apred_mc /\ read RIP s = word(pc+13) /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\ read R12 s = n)
     ht_ai_change`,
  REWRITE_TAC[ht_ai_change;SOME_FLAGS;GSYM VAL_EQ_0] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_AINTRO_EXEC [1;2;3] THEN ENSURES_FINAL_STATE_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AI_PRED_BYTES) THEN ASM_REWRITE_TAC[]);;

let ht_ai_frame = new_definition
 `ht_ai_frame stack buf k s t <=>
    read RBX t = read RBX s /\ read R13 t = read R13 s /\
    ht_protected (ht_ai_writes stack buf k) s t`;;

let HT_AI_PUSH_FRAME = prove
 (`!stack buf k s t. ht_chn_push stack s t ==> ht_ai_frame stack buf k s t`,
  REWRITE_TAC[ht_ai_frame;ht_ai_writes;ht_chn_push] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_AI_READ_FRAME = prove
 (`!stack buf k s t. ht_ar_frame (word_sub stack (word 8)) buf k s t ==>
    ht_ai_frame stack buf k s t`,
  REWRITE_TAC[ht_ar_frame;ht_ar_writes;ht_ai_frame;ht_ai_writes;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

let HT_AI_TRANS = prove
 (`!stack buf k s t u. ht_ai_frame stack buf k s t /\ ht_ai_frame stack buf k t u
     ==> ht_ai_frame stack buf k s u`,
  REWRITE_TAC[ht_ai_frame;ht_protected] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HT_AI_CHANGE_FRAME = prove
 (`!stack buf k s t. ht_ai_change s t ==> ht_ai_frame stack buf k s t`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HT_AI_KEEP) THEN
  ASM_REWRITE_TAC[ht_ai_frame;ht_protected;READ_COMPONENT_COMPOSE]);;

let HT_AI_PRED_FRAME = prove
 (`!stack buf k s t. ht_ap_changes stack s t ==> ht_ai_frame stack buf k s t`,
  REWRITE_TAC[ht_ai_frame;ht_ai_writes;ht_ap_changes] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_AI_PRED_ROWS = prove
 (`!stack buf k a prefix zs fields s t.
    ALL (nonoverlapping (word_sub stack (word 8),8))
      [(a,LENGTH(APPEND prefix (CONS (word 93:byte) zs)));(buf,16*k)] /\
    LENGTH fields <= k /\ ht_ds_rows (word_add a (word(SUC(LENGTH prefix)))) zs fields buf s /\
    ht_ap_changes stack s t ==>
    ht_ds_rows (word_add a (word(SUC(LENGTH prefix)))) zs fields buf t`,
  REWRITE_TAC[ALL;LENGTH_APPEND;LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AP_KEEP) THEN
  MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
   [`[(word_add a (word(SUC(LENGTH(prefix:byte list)))):int64,LENGTH(zs:byte list));
      (buf:int64,16*LENGTH(fields:string list))]`;
    `[(word_sub stack (word 8):int64,8)]`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_DS_ROWS_FOOTPRINT;ALLPAIRS;ALL] THEN CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_AI_LIVE = prove
 (`!stack buf k layout cells ends room limit tys tms db s t.
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_ai_writes stack buf k) /\
    ALLPAIRS nonoverlapping (ht_proof_regions (FST layout) cells ends room limit)
                            (ht_ai_writes stack buf k) /\
    ht_ai_frame stack buf k s t /\ ht_decls layout tys tms s /\
    ht_proof_store (FST layout) cells ends room limit tms db s ==>
    ht_decls layout tys tms t /\ ht_proof_store (FST layout) cells ends room limit tms db t`,
  REWRITE_TAC[ht_ai_frame] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
     [`ht_regions layout`;`ht_ai_writes stack buf k`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_DECLS_FOOTPRINT];
    MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
     [vsubst [mk_icomb(`FST:A#B->A`,ht_chn_layout),`ctx:int64`]
        `ht_proof_regions ctx cells ends room limit`;
      `ht_ai_writes stack buf k`;`s:x86state`] THEN ASM_REWRITE_TAC[HT_STORE_FOOTPRINT]]);;

let HT_AI_STACK = prove
 (`!layout cells ends room limit stack buf k.
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_ai_writes stack buf k) /\
    ALLPAIRS nonoverlapping (ht_proof_regions (FST layout) cells ends room limit)
                            (ht_ai_writes stack buf k)
    ==> ALLPAIRS nonoverlapping
      (APPEND (ht_regions layout) (ht_proof_regions (FST layout) cells ends room limit))
      [(ht_ar_top (word_sub stack (word 8)),16)] /\
    ALL (nonoverlapping (word_sub stack (word 8),8)) (ht_regions layout)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_proof_regions;ht_regions;ht_ai_writes;ALLPAIRS;
              ht_ar_top;ALL;APPEND;FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_AI_NAMES = prove
 (`!fields:string list. 3 <= LENGTH fields ==>
    ?opname absname repname vs. fields = CONS opname (CONS absname (CONS repname vs))`,
  GEN_TAC THEN MAP_EVERY (fun q ->
    MP_TAC(ISPEC q list_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
       (X_CHOOSE_THEN (mk_var("x" ^ fst(dest_var q),`:string`))
        (X_CHOOSE_THEN (mk_var("t" ^ fst(dest_var q),`:string list`)) SUBST_ALL_TAC))) THEN
    TRY (REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC))
    [`fields:string list`;`tfields:string list`;`ttfields:string list`] THEN
  MESON_TAC[]);;

let ht_ai_fact = new_definition
 `ht_ai_fact policy ds tys tms db bs u j ty p fields <=>
    ht_slot tys u ty /\ ht_slot tms j p /\ typeof p = Fun ty Bool /\
    ?opname absname repname vs h.
      fields = CONS opname (CONS absname (CONS repname vs)) /\
      let d = HSubset opname (ht_new_index ds opname) absname repname vs p in
      ht_full_subset ds tys tms (LENGTH db) (MAP val (bs:byte list)) = SOME(d,h) /\
      ht_subset_test ds db h d /\ ht_inhabited policy ds d`;;

let HT_AI_FACT = prove
 (`!policy ds tys tms db bs u j i ty p w fields zs.
    ht_full_db policy ds db /\
    ht_decode_trio (LENGTH tys) (LENGTH tms) (LENGTH db) (MAP val (bs:byte list)) =
           SOME(u,j,i,CONS 93 (MAP val (zs:byte list))) /\
    ht_slot tys u ty /\ ht_slot tms j p /\ ht_slot db i ([],Comb p w) /\
    ht_descriptor (CONS 93 (MAP val zs)) = SOME fields /\ 3 <= LENGTH fields /\
    typeof p = Fun ty Bool
    ==> ht_ai_fact policy ds tys tms db bs u j ty p fields`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `opname:string` (X_CHOOSE_THEN `absname:string`
    (X_CHOOSE_THEN `repname:string` (X_CHOOSE_THEN `vs:string list` SUBST_ALL_TAC))) o
    MATCH_MP HT_AI_NAMES) THEN
  ASM_REWRITE_TAC[ht_ai_fact] THEN
  MAP_EVERY EXISTS_TAC [`opname:string`;`absname:string`;`repname:string`;
    `vs:string list`;`LENGTH(db:(term list#term)list)-1-i`] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC HT_AH_SUBSET THEN MAP_EVERY EXISTS_TAC
    [`u:num`;`j:num`;`CONS 93 (MAP val (zs:byte list))`;`ty:type`;`w:term`] THEN
  ASM_REWRITE_TAC[]);;

let ht_ai_result = new_definition
 `ht_ai_result stack ra policy ds tys tms db a bs buf k s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
    (read RAX s = word 0 \/ read RAX s = word 1 /\
     ?u j ty p fields prefix zs.
       ht_ai_fact policy ds tys tms db bs u j ty p fields /\
       bs = APPEND prefix (CONS (word 93:byte) zs) /\
       ht_ds_rows (word_add a (word(SUC(LENGTH prefix)))) zs fields buf s /\
       3 <= LENGTH fields /\ LENGTH fields <= k /\
       read R14 s = word u /\ read RBP s = word j /\ read R12 s = word(LENGTH fields))`;;

let HT_AI_ROWS = prove
 (`!pc stack a bs tbl ctx buf k prefix zs fields s t v.
    ht_ai_room pc stack a bs tbl ctx buf k /\ bs = APPEND prefix (CONS (word 93) zs) /\
    LENGTH fields <= k /\ ht_ds_rows (word_add a (word(SUC(LENGTH prefix)))) zs fields buf s /\
    ht_ai_change s t /\ ht_ap_changes stack t v ==>
    ht_ds_rows (word_add a (word(SUC(LENGTH prefix)))) zs fields buf v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_AI_PRED_ROWS THEN
  MAP_EVERY EXISTS_TAC [`stack:int64`;`k:num`;`t:x86state`] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o GEN_REWRITE_RULE I [ht_ai_room]) THEN
  UNDISCH_THEN `(bs:byte list) = APPEND prefix (CONS (word 93) zs)` SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN TRY (NONOVERLAPPING_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
   [`[(word_add a (word(SUC(LENGTH(prefix:byte list)))):int64,LENGTH(zs:byte list));
      (buf:int64,16*LENGTH(fields:string list))]`;
    `[]:(int64#num)list`;`s:x86state`] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AI_KEEP) THEN
  ASM_REWRITE_TAC[HT_DS_ROWS_FOOTPRINT;ALLPAIRS;ALL;ht_protected;READ_COMPONENT_COMPOSE]);;

let ht_ai_finish_spec =
 `!layout pc stack ra a bs tbl ctx buf k policy ds tys tms db.
    ht_ai_room pc stack a bs tbl ctx buf k /\ ht_space layout /\
    LENGTH tys < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\
    ALL (nonoverlapping (word_sub stack (word 8),8)) (ht_regions layout) /\
    ht_full_db policy ds db ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_aintro_mc /\
          read (memory :> bytes64 stack) s = ra /\ read RBX s = FST layout /\
          ht_decls layout tys tms s /\
          ht_ar_result (word_sub stack (word 8)) (word(pc+5)) a bs buf k tys tms db s)
     (ht_ai_result stack ra policy ds tys tms db a bs buf k)
     (ht_ai_frame stack buf k)`;;

let HT_AI_FINISH = prove
 (ht_ai_finish_spec,
  REWRITE_TAC[ensures;ht_ar_result;WORD_RULE `word_add (word_sub x y) y = x`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN
  ASM_CASES_TAC `read RAX s = word 0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_AI_FAIL) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[ht_tyr_bad])
      (ASSUME_TAC o MATCH_MP (SPECL [`stack:int64`;`buf:int64`;`k:num`] HT_AI_CHANGE_FRAME))) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_ai_result];ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`read RAX s`] HT_AI_NEXT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AI_KEEP) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AI_ROOM) THEN
  MP_TAC(SPECL [ht_chn_layout;`tys:type list`;`tms:term list`;`u:num`;`j:num`;`ty:type`;
    `p:term`;`pc+13`;`stack:int64`;`ra:int64`] HT_APRED_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_FRAME THEN
    MAP_EVERY EXISTS_TAC [`ht_regions layout`;`[]:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_DECLS_FOOTPRINT;ht_protected;READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[GSYM ALLPAIRS_MEM;MEM];
    ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_ai_frame stack buf k s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AI_TRANS THEN EXISTS_TAC `t:x86state` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_AI_CHANGE_FRAME;MATCH_MP_TAC HT_AI_PRED_FRAME] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AP_KEEP) THEN
  UNDISCH_THEN `(bs:byte list) = APPEND prefix (CONS (word 93) zs)` SUBST_ALL_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_ai_result] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`u:num`;`j:num`;`ty:type`;`p:term`;`fields:string list`;
   `prefix:byte list`;`zs:byte list`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_AI_FACT THEN MAP_EVERY EXISTS_TAC [`i:num`;`w:term`;`zs:byte list`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_AI_ROWS THEN MAP_EVERY EXISTS_TAC [`pc:num`;`stack:int64`;
      `APPEND prefix (CONS (word 93:byte) zs)`;`tbl:int64`;`ctx:int64`;`k:num`;`s:x86state`;`t:x86state`] THEN
    ASM_REWRITE_TAC[]]);;

let HT_AI_LINK = prove
 (`!pc stack ra a bs tbl ctx buf k nt nm nth s u.
    ht_ai_room pc stack a bs tbl ctx buf k /\
    ht_ai_entry pc stack ra a bs tbl ctx buf k nt nm nth s /\
    ht_ai_frame stack buf k s u ==>
    bytes_loaded u (word pc) ht_aintro_mc /\
    read (memory :> bytes64 stack) u = ra /\ read RBX u = ctx`,
  REWRITE_TAC[ht_ai_entry;ht_ai_frame;bytes_loaded;GSYM ht_input] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AI_ROOM) THEN
  MP_TAC(SPECL [`ht_ai_writes stack buf k`;`s:x86state`;`u:x86state`;`stack:int64`;`8`]
    HT_PROTECTED_WORDS) THEN
  ASM_REWRITE_TAC[ht_same_words] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
  ASM_REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES;LE_REFL] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [`ht_ai_writes stack buf k`;`s:x86state`] THEN
  ASM_REWRITE_TAC[fst HT_AINTRO_EXEC]);;

let ht_aintro_spec =
 `!region:A->int64#num. !names live scratch pc stack ra a bs tbl ctx layout cells ends room limit
      policy ds tys tms db buf k.
    ht_ai_room pc stack a bs tbl ctx buf k /\
    LENGTH tys < 2 EXP 64 /\ LENGTH tms < 2 EXP 64 /\ LENGTH db < 2 EXP 64 /\
    ctx = FST layout /\ ht_space layout /\ ht_full_db policy ds db /\
    ht_ah_separate region names live scratch (ht_ar_top (word_sub stack (word 8)))
                   layout cells ends room limit /\
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_ai_writes stack buf k) /\
    ALLPAIRS nonoverlapping (ht_proof_regions (FST layout) cells ends room limit)
                            (ht_ai_writes stack buf k) ==>
    ensures x86
     (\s. ht_ai_entry pc stack ra a bs tbl ctx buf k (LENGTH tys) (LENGTH tms) (LENGTH db) s /\
          ht_decls layout tys tms s /\ ht_proof_store (FST layout) cells ends room limit tms db s)
     (ht_ai_result stack ra policy ds tys tms db a bs buf k)
     (ht_ai_frame stack buf k)`;;

let HT_AINTRO_MACHINE = prove
 (ht_aintro_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_AI_ROOM) THEN
  MP_TAC(SPEC_ALL HT_AI_STACK) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`a:int64`;`bs:byte list`;`tbl:int64`;
    `ctx:int64`;`buf:int64`;`k:num`;`LENGTH(tys:type list)`;`LENGTH(tms:term list)`;
    `LENGTH(db:(term list#term)list)`] HT_AI_START) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP (SPECL [`stack:int64`;`buf:int64`;`k:num`] HT_AI_PUSH_FRAME)) THEN
  MP_TAC(SPECL [`region:A->int64#num`;`names:A list`;`live:A list`;`scratch:A`;
    `pc+113`;`word_sub stack (word 8):int64`;`word(pc+5):int64`;`a:int64`;`bs:byte list`;
    `tbl:int64`;`ctx:int64`;ht_chn_layout;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;
    `tys:type list`;`tms:term list`;`db:(term list#term)list`;`buf:int64`;`k:num`] HT_AREAD_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [MP_TAC(SPEC_ALL HT_AI_LIVE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_ai_frame stack buf k s u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_AI_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_AI_READ_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [ht_chn_layout;`pc:num`;`stack:int64`;`ra:int64`;`a:int64`;`bs:byte list`;
    `tbl:int64`;`ctx:int64`;`buf:int64`;`k:num`;`policy:term->bool`;`ds:ht_entry list`;
    `tys:type list`;`tms:term list`;`db:(term list#term)list`] HT_AI_FINISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [MP_TAC(INST [`u:x86state`,`t:x86state`] (SPEC_ALL HT_AI_LIVE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
    MP_TAC(INST [`LENGTH(tys:type list)`,`nt:num`;`LENGTH(tms:term list)`,`nm:num`;
      `LENGTH(db:(term list#term)list)`,`nth:num`] (SPEC_ALL HT_AI_LINK)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_AI_TRANS THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]);;
