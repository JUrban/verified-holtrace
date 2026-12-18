(* The untrusted adapter must supply zero symbol slots and the checked
   buffers. The call starts at the first definition with no open claim. *)
needs "../../proof/outer_extra.ml";;

let ht_outer_blank = new_definition
 `ht_outer_blank ctx root pins axs symbols nc s <=>
    ht_xa_views ctx axs s /\
    ht_pins root pins s /\
    read (memory :> bytes64 (word_add ctx (word 368))) s = symbols /\
    read (memory :> bytes64 (word_add ctx (word 376))) s = root /\
    read (memory :> bytes64 (word_add ctx (word 384))) s = word(LENGTH pins) /\
    read (memory :> bytes64 (word_add ctx (word 392))) s = word 0 /\
    (!j. j <= nc ==> read (memory :> bytes64 (ht_cell symbols j)) s = word 0)`;;

let ht_outer_entry = new_definition
 `ht_outer_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
      root pins ptr ws axs symbols nc s <=>
    ht_sg_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids ptr ws s /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_outer_blank (FST layout) root pins axs symbols nc s`;;

let HT_OUTER_BLANK = prove
 (`!pc ctx root pins ptr ws axs symbols nc whole s.
    ht_fp_plan pins whole /\ ht_outer_blank ctx root pins axs symbols nc s /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\ ht_sg_goal ctx ptr ws s ==>
    ht_outer_extra pc ctx root pins ptr ws axs symbols nc [] (REVERSE whole) F [] NONE s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_blank;ht_outer_extra;ht_outer_fixed;
    ht_outer_position;ht_outer_tag;ht_pin_at;LENGTH;MULT_CLAUSES;WORD_ADD_0;BITVAL_CLAUSES] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[HT_OD_EMPTY] THEN
  FIRST_ASSUM (fun h -> MP_TAC(MATCH_MP HT_FP_LENGTH
    (CONJ h (SPEC `whole:(string#term option)list` HT_FP_START)))) THEN SIMP_TAC[LENGTH;ADD_CLAUSES]);;

let ht_outer_prefix_args =
  [`a:int64`;`bs:byte list`;`pc:num`;`stack:int64`;mk_var("layout",type_of ht_layout_tm);
   `classes:int64`;`cells:int64`;`ends:int64`;`room:num`;`limit:num`;mk_var("pool",type_of ht_projection_tm);
   `base:int64`;`cap:num`;`lb:int64`;`lc:num`;`lh:int64`;`ids:int64`;`ra:int64`;`b:int64`;`x:int64`;`y:int64`];;

let ht_outer_params = ht_outer_prefix_args @
  [`root:int64`;`pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`;
   `ptr:int64`;`ws:int16 list`;`axs:num->int64#int16 list`;`symbols:int64`;`nc:num`];;

let ht_outer_start_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
    ra b x y root pins ptr ws axs symbols nc whole s.
    ht_sg_layout a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids ptr ws /\
    ht_outer_space pc stack layout cells ends room limit pool base cap lb lc lh ids root pins ptr ws axs symbols nc /\
    ht_fp_plan pins whole /\
    ht_outer_entry a bs pc stack ra b x y layout classes cells ends room limit pool base cap lb lc lh ids
      root pins ptr ws axs symbols nc s ==>
    ht_drive_begin a bs pc stack ra b x y (FST layout) s /\
    (!body u. bs = APPEND ht_magic body /\
              ht_drive_init_frame stack s u /\ ht_drive_saved stack ra b x y u ==>
       ht_outer_state pc stack layout classes cells ends room limit pool base cap lb lc lh ids
        ra b x y root pins ptr ws axs symbols nc whole (word_add a (word 11)) body ht_opaque_initial u)`;;

let HT_OUTER_START = prove
 (ht_outer_start_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_entry;ht_sg_entry;ht_ev_entry;ht_sg_layout;
    ht_outer_space;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  let more = vsubst [ht_t_ctx,`ctx:int64`]
    `ht_outer_extra pc ctx root pins ptr ws axs symbols nc [] (REVERSE whole) F [] NONE` in
  MP_TAC(SPECL (ht_outer_prefix_args@[more;`s:x86state`]) HT_EV_START) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[HT_OUTER_EXTRA_SAFE;HT_OUTER_BLANK];STRIP_TAC] THEN
  ASM_REWRITE_TAC[ht_outer_state;ht_opaque_initial] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `REVERSE(whole:(string#term option)list)` THEN REWRITE_TAC[HT_FP_START;ht_outer_run;ht_outer_keep] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`body:byte list`;`u:x86state`]) THEN ASM_REWRITE_TAC[ht_initial]);;

let ht_outer_st = `(tys:type list,tms:term list,db:(term list#term)list,ns:(num list)list,pending:ht_rule option)`;;
