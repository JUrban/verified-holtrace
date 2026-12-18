(* Install the checked declaration by its physical slot. The next
   pin advances only after the name and the equation have matched. *)
needs "../../proof/opaque_decode.ml";;

let ht_oi_probe_frame = new_definition
 `ht_oi_probe_frame = MAYCHANGE [RIP;RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

let HT_OI_PROBE_KEEP = prove
 (`!s t. ht_oi_probe_frame s t ==> ht_og_saved s t /\ read RAX t = read RAX s /\
    read R14 t = read R14 s`,
  REWRITE_TAC[ht_oi_probe_frame;ht_og_saved;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let HT_OI_PROBE = prove
 (`!pc ctx ptr j v.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+536) /\ read RBX s = ctx /\ read RAX s = j /\
          read (memory :> bytes64 (word_add ctx (word 368))) s = ptr /\
          read (memory :> bytes64 (ht_cell ptr (val j))) s = v)
     (\s. if v = word 0 then read RIP s = word(pc+554) /\ read RDX s = ptr
          else read RIP s = word(pc+737))
     ht_oi_probe_frame`,
  REWRITE_TAC[ht_oi_probe_frame;ht_cell;SOME_FLAGS] THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_OG_EXEC [1;2] THEN ht_og_branch `v:int64 = word 0` 3 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ht_oi_frame = new_definition
 `ht_oi_frame ctx ptr j =
    MAYCHANGE [RIP;RAX;R14;RSP] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (ht_cell ptr j);
               memory :> bytes64 (word_add ctx (word 376));
               memory :> bytes64 (word_add ctx (word 384));
               memory :> bytes64 (word_add ctx (word 392))]`;;

let ht_oi_store_spec =
 `!pc stack ra ctx ptr pin i j n.
    ALLPAIRS nonoverlapping [(ctx,408);(ht_cell ptr (val j),8)] [(word pc,3400);(stack,8)] /\
    nonoverlapping (ctx,408) (ht_cell ptr (val j),8) ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_opaquegate_mc /\
          read RIP s = word(pc+554) /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RBX s = ctx /\ read RDX s = ptr /\ read RAX s = j /\ read R14 s = word i /\
          read (memory :> bytes64 (word_add ctx (word 376))) s = pin /\
          read (memory :> bytes64 (word_add ctx (word 384))) s = word(SUC n))
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 1 /\
          read (memory :> bytes64 (ht_cell ptr (val j))) s = word(SUC i) /\
          read (memory :> bytes64 (word_add ctx (word 376))) s = word_add pin (word 48) /\
          read (memory :> bytes64 (word_add ctx (word 384))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = word 1)
     (ht_oi_frame ctx ptr (val j))`;;

let HT_OI_STORE = prove
 (ht_oi_store_spec,
  REWRITE_TAC[ht_oi_frame;SOME_FLAGS;ALLPAIRS;ALL;ht_cell] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_OG_EXEC (1--7) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_RULE `word_sub (word(SUC n)) (word 1):int64 = word n`;
    WORD_RULE `word_add (word i) (word 1):int64 = word(SUC i)`]);;

let ht_oi_writes = new_definition
 `ht_oi_writes ctx ptr j = [(ht_cell ptr j,8); (word_add ctx (word 376),24)]`;;

let HT_OI_KEEP = prove
 (`!ctx ptr j s t. ht_oi_frame ctx ptr j s t ==>
    ht_claim_regs s t /\ ht_protected (ht_oi_writes ctx ptr j) s t`,
  REWRITE_TAC[ht_oi_frame;ht_claim_regs;ht_oi_writes;ht_cell] THEN HT_PROTECT_TAC);;

let HT_OI_OTHER = prove
 (`!ctx ptr nc i j s t.
    nc < 2 EXP 31 /\ i <= nc /\ j <= nc /\ ~(j = i) /\
    nonoverlapping (ctx,408) (ptr,8*SUC nc) /\
    ht_protected (ht_oi_writes ctx ptr i) s t ==>
    read (memory :> bytes64 (ht_cell ptr j)) t = read (memory :> bytes64 (ht_cell ptr j)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ht_oi_writes ctx ptr i`;`s:x86state`;`t:x86state`;`ht_cell ptr j`;`8`]
    HT_PROTECTED_WORDS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_oi_writes;ALL;ht_same_words;ht_cell] THEN
  ANTS_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[WORD_ADD_0;ARITH]);;

let HT_OI_INSTALL = prove
 (`!ctx ptr nc env tms s t name rhs i j.
    nc < 2 EXP 31 /\ j <= nc /\ nonoverlapping (ctx,408) (ptr,8*SUC nc) /\
    ht_od_table ptr nc env tms s /\ ht_intro env name rhs /\ SUC i < 2 EXP 64 /\
    ht_slot tms i (Var (ht_user name) (typeof rhs) === rhs) /\
    ht_oi_frame ctx ptr j s t /\ read (memory :> bytes64 (ht_cell ptr j)) t = word(SUC i) ==>
    ht_od_table ptr nc (CONS (name,rhs) env) tms t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OI_KEEP) THEN
  MATCH_MP_TAC HT_OD_INSERT THEN MAP_EVERY EXISTS_TAC [`s:x86state`;`i:num`;`j:num`] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_intro] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_intro`)) THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_OI_OTHER THEN
  MAP_EVERY EXISTS_TAC [`ctx:int64`;`nc:num`;`j:num`] THEN ASM_REWRITE_TAC[]);;
