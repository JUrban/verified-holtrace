(* The same row supplies the name and both empty comparison vectors.
   The reader is shared by C before advancing and t immediately after,
   including the second stack depth used by the anchor monitor. *)
needs "../../proof/typed_claim.ml";;
needs "../../proof/outer_more.ml";;

let ht_td_reader_space = new_definition
 `ht_td_reader_space a bs pc callsp layout classes root pins symbols nc <=>
    ht_outer_compare_place pc callsp layout root pins /\
    nonoverlapping (word_sub callsp (word 24),24) (word(pc+15185),3578) /\
    nonoverlapping (word_sub callsp (word 24),24) (classes,512) /\
    ALL (nonoverlapping (a,LENGTH(bs:byte list)))
      [(word_sub callsp (word 24),24);(ht_oc_area callsp,3146120)] /\
    nonoverlapping (symbols,8*SUC nc) (ht_oc_area callsp,3146120) /\
    nc = ht_outer_names layout`;;

let HT_TD_ROW = prove
 (`!pins i name. ALL ht_pin_bounds pins /\ ALL ht_td_empty_row pins /\
    i < LENGTH pins /\ MAP val (SND(FST(EL i pins))) = ht_text name ==>
    ?na ys ip tp. EL i pins = ((na,ys),(ip,[]),(tp,[])) /\
          LENGTH ys < 2 EXP 64 /\ MAP val ys = ht_text name`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_EL] THEN STRIP_TAC THEN
  REPEAT (FIRST_X_ASSUM (MP_TAC o SPEC `i:num`)) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (MP_TAC o check (is_eq o concl)) THEN
  SPEC_TAC (`EL i (pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)`,
    `row:(int64#byte list)#(int64#int16 list)#int64#int16 list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_td_empty_row;ht_pin_bounds;FST;SND;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`p1:int64`;`p2:byte list`;`p1':int64`;`p1'':int64`] THEN ASM_REWRITE_TAC[]);;

let ht_td_reader_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s fresh intro i pin name.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_reader_space a bs pc (ht_td_sp watch (word_sub stack (word 24))) layout classes root pins symbols nc /\
    ht_td_selected job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) fresh s /\
    read (memory :> bytes64 (word_add (FST layout) (word 376))) s = pin /\
    i < LENGTH pins /\ MAP val (SND(FST(EL i pins))) = ht_text name /\ ~(name = "") /\
    pin = ht_pin_at root (if intro then i else SUC i) ==>
    ?na ys ip tp names types nodes.
      EL i pins = ((na,ys),(ip,[]),(tp,[])) /\ LENGTH ys < 2 EXP 64 /\ MAP val ys = ht_text name /\
      ht_sg_stores layout tys tms names types nodes s /\
      ht_oc_ready intro (pc+15185) (pc+6691) (ht_td_sp watch (word_sub stack (word 24))) (FST layout) pin
        (read (memory :> bytes64 (FST layout)) s)
        (read (memory :> bytes64 (word_add (FST layout) (word 32))) s)
        (read (memory :> bytes64 (word_add (FST layout) (word 64))) s)
        (if intro then ip else tp) [] names types nodes tms s /\
      ht_ox_source intro (pc+15185) (ht_td_sp watch (word_sub stack (word 24))) (FST layout) pin
        (word_add u (word 1)) xs (if intro then na else word 0) (if intro then ys else [])
        classes (LENGTH tms) s /\
      ht_fz_more intro (ht_td_sp watch (word_sub stack (word 24))) (FST layout)
        pin name (ht_td_env ds) tms names types nodes s`;;

let ht_td_watched_sp = `ht_td_sp watch (word_sub stack (word 24))`;;

let HT_TD_READER = prove
 (ht_td_reader_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_reader_space;ht_td_selected] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_PLACE) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_config]) THEN
  MP_TAC(SPEC_ALL HT_TD_ROW) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_TD_COUNTS (CONJ h k)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_extra]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_fixed]) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OUTER_STASH o CONJUNCT1 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HT_OUTER_VIEW] o CONJUNCT1 o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  FIRST_ASSUM (ASSUME_TAC o (fun h -> MATCH_MP
    (SPEC_ALL (REWRITE_RULE[ht_sg_equipped] HT_SG_EQUIPPED)) h) o
    REWRITE_RULE[GSYM ADD_ASSOC;ARITH] o el 5 o CONJUNCTS o GEN_REWRITE_RULE I [ht_outer_base]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_static] o GEN_REWRITE_RULE I [ht_outer_base]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SG_STORES) THEN
  FIRST_ASSUM (ASSUME_TAC o el 9 o CONJUNCTS o GEN_REWRITE_RULE I [ht_td_chosen]) THEN
  let sp = ht_td_watched_sp and s = `s:x86state` and args = ht_td_parts [4] @
    [`tys:type list`;`tms:term list`] @ ht_td_x_tables in
  let desc = [`na:int64`;`ys:byte list`;`ip:int64`;`[]:int16 list`;`tp:int64`;`[]:int16 list`] in
  MP_TAC(SPECL (ht_td_parts [0;1] @ ht_td_row @
    [vsubst [sp,`callsp:int64`] `[(word_sub callsp (word 24),24);(ht_oc_area callsp,3146120)]`]) HT_TD_ARGS_CLEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[ALL] THEN STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC ([`na:int64`;`ys:byte list`;`ip:int64`;`tp:int64`] @ ht_td_x_tables) THEN
  MP_TAC(SPECL (args @ [`pc:num`;sp] @ ht_td_parts [27;28] @ [`i:num`;`pin:int64`;`intro:bool`] @ desc @
    [`word_add u (word 1):int64`;`xs:byte list`;`classes:int64`;s]) HT_OUTER_COMPARE) THEN
  ANTS_TAC THENL
   [REPEAT (FIRST [CONJ_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC]) THEN
    TRY (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM MATCH_ACCEPT_TAC) THEN REWRITE_TAC[LENGTH;ARITH];
    REWRITE_TAC[COND_ID] THEN STRIP_TAC] THEN
  MP_TAC(SPECL ([`pc:num`;sp] @ ht_td_parts [4;27;28;30;31] @ [`ht_td_env ds`] @ tl args @
    [s;`intro:bool`;`i:num`] @ desc @ [`name:string`;`pin:int64`]) HT_OUTER_MORE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;DISCH_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC);;
