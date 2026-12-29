(* The start address is pc. The data are just before it. The 125 bytes
   of instructions fall through into the ordinary compact call. *)
needs "../../proof/startup_preserve.ml";;

let ht_start_args = new_definition
 `ht_start_args a bs pc stack ra b x y ctx root pins ptr ws s <=>
    bytes_loaded s (word pc) (ht_typed_program ht_ten_tail) /\
    read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = b /\ read R12 s = x /\ read R13 s = y /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RDX s = ctx /\ ht_input s a bs /\
    read (memory :> bytes64 (word_add ctx (word 376))) s = root /\
    read (memory :> bytes64 (word_add ctx (word 384))) s = word(LENGTH pins) /\
    ht_pins root pins s /\ ht_sg_goal ctx ptr ws s /\
    read (memory :> bytes64 (word_add ctx (word 392))) s = word 0`;;

let ht_start_external = new_definition
 `ht_start_external a bs pc stack ctx root pins ptr ws classes writes <=>
    ht_start_ctx ctx writes /\
    ALL (nonoverlapping (word pc,25981)) writes /\
    ALL (nonoverlapping (classes:int64,515)) writes /\
    ALL (nonoverlapping (a:int64,LENGTH(bs:byte list))) writes /\
    ALL (nonoverlapping (stack:int64,8)) writes /\
    ht_pins_clear root pins writes /\ ht_sg_clear ctx ptr ws writes`;;

let HT_START_ARGS = prove
 (`!a bs pc stack ra b x y ctx root pins ptr ws classes tybase tbl op s t.
    ht_start_external a bs pc stack ctx root pins ptr ws classes (ht_start_writes ctx tybase tbl op) /\
    ht_start_frame ctx tybase tbl op s t /\
    bytes_loaded s classes ht_start_data /\
    ht_start_args a bs pc stack ra b x y ctx root pins ptr ws s /\ read RIP t = word pc ==>
    bytes_loaded t classes ht_start_data /\
    ht_td_entry a bs pc stack ra b x y ctx root pins t /\
    ht_sg_goal ctx ptr ws t /\ read (memory :> bytes64 (word_add ctx (word 392))) t = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_start_external;ht_start_frame;ht_start_args;ht_td_entry] THEN
  STRIP_TAC THEN HT_START_CONTEXT_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT;
    MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_PROTECTED_INPUT;
    MATCH_MP_TAC HT_PINS_KEEP;MATCH_MP_TAC HT_SG_KEEP] THEN
  MAP_EVERY EXISTS_TAC [`ht_start_writes ctx tybase tbl op`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_START_DATA_LENGTH;HT_TYPED_LENGTH;GSYM (REWRITE_RULE[GSYM ht_input] bytes_loaded)]);;

let ht_start_guard = new_definition
 `ht_start_guard a bs pc stack layout ends pool lh ptr ws op root pins axs symbols nc vr vectors
       tybase tbl <=>
    ht_start_site pc (FST layout) tybase tbl op /\ ht_start_mapping layout tybase tbl /\
    ht_start_external a bs (pc+125) stack (FST layout) root pins ptr ws
      (word_sub (word pc) (word 515)) (ht_start_writes (FST layout) tybase tbl op) /\
    ht_start_buffers layout ends pool lh (ht_start_writes (FST layout) tybase tbl op) /\
    ht_start_views (FST layout) axs symbols nc vr vectors (ht_start_writes (FST layout) tybase tbl op)`;;

let ht_start_entry = new_definition
 `ht_start_entry job a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl s <=>
    bytes_loaded s (word_sub (word pc) (word 515)) ht_start_data /\
    bytes_loaded s (word pc) ht_startup_mc /\ read RIP s = word pc /\
    ht_start_pointers (FST layout) tybase tbl op s /\
    ht_start_args a bs (pc+125) stack ra b x y (FST layout) root pins ptr ws s /\
    ht_start_blank layout cells ends room limit pool arena count lb lc lh ids s /\
    ht_start_catalog job (FST layout) op bijbase size axs symbols nc vr vectors s`;;

let HT_START_ENTRY = prove
 (`!job a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl s t.
    ht_start_guard a bs pc stack layout ends pool lh ptr ws op root pins axs symbols nc vr vectors
       tybase tbl /\
    ht_start_entry job a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl s /\
    read RIP t = word(pc+125) /\
    ht_started (word_sub (word pc) (word 515)) (FST layout) tybase tbl op t /\
    ht_start_changes (FST layout) tybase tbl op s t ==>
    ht_task_startup job a bs (pc+125) stack layout (word_sub (word pc) (word 515))
       cells ends room limit pool arena count lb lc lh ids ra b x y ptr ws
       (word_add (word_sub (word pc) (word 515)) (word 512)) op bijbase size root pins axs symbols nc vr vectors t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_start_entry;ht_start_guard] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> let th = MATCH_MP HT_START_FRAME h in
    ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_start_frame] th)) THEN
  MP_TAC(INST [ht_t_ctx,`ctx:int64`;`pc+125`,`pc:num`;
      `word_sub (word pc) (word 515):int64`,`classes:int64`] (SPEC_ALL HT_START_ARGS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  ASM_REWRITE_TAC[ht_task_startup] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_START_RESET THEN MAP_EVERY EXISTS_TAC [`tybase:int64`;`tbl:int64`;`op:int64`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_START_BLANK;
    MATCH_MP_TAC HT_START_CLEAN THEN MAP_EVERY EXISTS_TAC [`tybase:int64`;`tbl:int64`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_START_CATALOG] THEN
  MAP_EVERY EXISTS_TAC [vsubst [ht_t_ctx,`ctx:int64`] `ht_start_writes ctx tybase tbl op`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let HT_START_THEN = prove
 (`!job a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl q.
    ht_start_guard a bs pc stack layout ends pool lh ptr ws op root pins axs symbols nc vr vectors
       tybase tbl /\
    hoare x86
      (ht_task_startup job a bs (pc+125) stack layout (word_sub (word pc) (word 515))
        cells ends room limit pool arena count lb lc lh ids ra b x y ptr ws
        (word_add (word_sub (word pc) (word 515)) (word 512)) op bijbase size root pins axs symbols nc vr vectors) q
    ==> hoare x86
      (ht_start_entry job a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl) q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hoare] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_start_entry]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_start_guard]) THEN
  FIRST_ASSUM (HT_CHAIN_TAC o MATCH_MP HT_STARTUP) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC HT_START_ENTRY THEN MAP_EVERY EXISTS_TAC [`tybase:int64`;`tbl:int64`;`s:x86state`] THEN
  ASM_REWRITE_TAC[]);;
