(* The untrusted manifest proposes the next name. Freshness follows
   from the initial scan and the count of names already consumed. *)
needs "../../proof/typed_c_update.ml";;
needs "../../proof/outer_live.ml";;

let HT_TD_C_FRONT = prove
 (`!root pins ds pin f rows. ht_td_manifest root pins ds pin (CONS f rows) ==>
    ?i name. SND(FST f) = ht_mf_key name /\ ht_symbol_fresh ds name /\ ~(name = "") /\
      i < LENGTH pins /\ pin = ht_pin_at root i /\
      MAP val (SND(FST(EL i pins))) = ht_text name`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_manifest;ht_td_names;MAP;SND;FST] THEN STRIP_TAC THEN
  let ys = mk_icomb(`SND:A#B->B`,mk_icomb(`FST:A#B->A`,el 3 ht_td_c_fields)) in
  let n = mk_icomb(mk_icomb(`MAP:(num->char)->num list->string`,`ht_char`),
            mk_icomb(`MAP (val:byte->num)`,ys)) in
  SUBGOAL_THEN (mk_eq(ys,mk_comb(`ht_mf_key`,n))) (LABEL_TAC "key") THENL
   [REWRITE_TAC[ht_mf_key;HT_OCTET_TEXT;HT_MF_BYTES];ALL_TAC] THEN
  FIRST_ASSUM (fun h -> USE_THEN "key" (ASSUME_TAC o MATCH_MP HT_NAMES_NEXT o
    (fun k -> ONCE_REWRITE_RULE[k] h))) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ht_symbol_fresh]) THEN
  MAP_EVERY EXISTS_TAC [mk_icomb(`LENGTH:A list->num`,mk_var("pre",type_of ht_nm_pins));n] THEN
  REMOVE_THEN "key" (fun h -> CONJ_TAC THENL [MATCH_ACCEPT_TAC h;ALL_TAC]) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;EL_APPEND;LT_REFL;SUB_REFL;EL;HD;HT_OCTET_TEXT] THEN
  ARITH_TAC);;

let ht_td_c_writes = new_definition
 `ht_td_c_writes callsp ctx symbols nc =
    [(ht_oc_area callsp,3146120); (word_add ctx (word 376),24);(symbols,8*SUC nc)]`;;

let ht_td_c_space = new_definition
 `ht_td_c_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors <=>
    ht_td_pick_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_monitor_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    !watch. let ctx = FST layout in
    let callsp = ht_td_sp watch (word_sub stack (word 24)) in
    let writes = ht_td_c_writes callsp ctx symbols nc in
    ALL (nonoverlapping (word_add ctx (word 504),8)) writes /\
    (watch ==> ALL (nonoverlapping (word_sub (word_sub stack (word 24)) (word 8),8)) writes) /\
    ht_td_reader_space a bs pc callsp layout classes root pins symbols nc /\
    ht_outer_live_place (pc+15185) callsp layout symbols nc /\
    ht_td_exit_clear a bs pc stack writes /\
    ALL (nonoverlapping (word_add ctx (word 400),8)) writes /\
    ht_outer_isolated pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_sg_clear ctx ptr ws writes /\
    ht_td_c_clear a bs pc layout ind opbase bijbase size root pins axs vr vectors writes`;;

let ht_td_c_w = list_mk_comb(`ht_td_c_writes`,[ht_td_watched_sp;ht_at_ctx] @ ht_td_parts [30;31]);;

let ht_td_c_enter_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req fresh s r pin f rows.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_c_space a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_selected job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) fresh s /\
    ht_td_manifest root pins ds pin (CONS f rows) /\
    read (memory :> bytes64 (word_add (FST layout) (word 376))) s = pin /\
    read (memory :> bytes64 (word_add (FST layout) (word 384))) s = word(LENGTH(CONS f rows)) /\
    ht_outer_guard_frame s r ==>
    ?name na ys ip names types nodes.
      SND(FST f) = ht_mf_key name /\ ht_symbol_fresh ds name /\ MAP val ys = ht_text name /\
      ht_ou_live (pc+15185) (ht_td_sp watch (word_sub stack (word 24))) (ht_td_ra watch pc) (FST layout)
        symbols nc (ht_td_env ds) tms names types nodes pin (LENGTH rows) r /\
      ht_oc_ready T (pc+15185) (pc+6691) (ht_td_sp watch (word_sub stack (word 24))) (FST layout) pin
        (read (memory :> bytes64 (FST layout)) s)
        (read (memory :> bytes64 (word_add (FST layout) (word 32))) s)
        (read (memory :> bytes64 (word_add (FST layout) (word 64))) s)
        ip [] names types nodes tms r /\
      ht_fz_more T (ht_td_sp watch (word_sub stack (word 24))) (FST layout)
        pin name (ht_td_env ds) tms names types nodes r /\
      ht_ox_source T (pc+15185) (ht_td_sp watch (word_sub stack (word 24))) (FST layout) pin
        (word_add u (word 1)) xs na ys classes (LENGTH tms) r`;;

let ht_td_c_machine = [`pc+15185`;`pc+6691`;ht_td_watched_sp;`ht_td_ra watch pc`;ht_at_ctx] @ ht_td_parts [30;31];;
let ht_td_c_rows = mk_var("rows",type_of ht_nm_pins);;
let ht_td_c_info = [`tms:term list`] @ ht_td_x_tables @ [`pin:int64`;mk_icomb(`LENGTH:A list->num`,ht_td_c_rows)];;
let ht_td_c_inputs = map ht_td_fetch [0;32;64] @ [`ip:int64`];;
let ht_td_c_args = [`word_add u (word 1):int64`;`xs:byte list`;`na:int64`;`ys:byte list`;`classes:int64`];;
let ht_td_c_site = ht_td_args @ ht_td_row @ [`watch:bool`] @ striplist dest_pair ht_td_st @ [`fresh:int64`;`s:x86state`];;

let HT_TD_C_ENTER = prove
 (ht_td_c_enter_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_c_space;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o SPEC `watch:bool`) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_C_FRONT) THEN
  MP_TAC(SPECL (ht_td_args @ ht_td_row @ [`watch:bool`] @ striplist dest_pair ht_td_st @
    [`s:x86state`;`fresh:int64`;`T`;`i:num`;`pin:int64`;`name:string`]) HT_TD_READER) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_selected]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_extra]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_fixed]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_chosen]) THEN
  MP_TAC(SPECL (ht_td_c_machine @ [`ht_td_env ds`] @ ht_td_c_info @ ht_td_c_inputs @
    [`[]:int16 list`] @ ht_td_c_args @ [`s:x86state`;`r:x86state`]) HT_OUTER_GUARD_KEEP) THEN
  ANTS_TAC THENL
   [REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
    MATCH_MP_TAC HT_OUTER_LIVE THEN EXISTS_TAC `tys:type list` THEN
    RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
    STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC ([`name:string`;`na:int64`;`ys:byte list`;`ip:int64`] @ ht_td_x_tables) THEN
  REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
  MATCH_MP_TAC HT_FZ_ADVANCE THEN EXISTS_TAC `s:x86state` THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_claim_regs] o MATCH_MP HT_OUTER_GUARD_FRAME) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OX_BEFORE THEN ASM_REWRITE_TAC[ht_og_saved;ht_claim_regs]);;
