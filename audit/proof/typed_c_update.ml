(* The C transition writes one name index and advances the descriptor
   by one row. The type directory and both bijection functions survive
   with their original interpretation and physical bounds. *)
needs "../../proof/typed_define.ml";;

let HT_TD_C_PINS = prove
 (`!pin f rest s. ht_pins pin (CONS f rest) s ==>
    ht_pins (word_add pin (word 48)) rest s`,
  REWRITE_TAC[ht_pins;LENGTH] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `SUC i`) THEN
  ASM_REWRITE_TAC[EL;TL;LT_SUC;ht_pin_at;ARITH_RULE `48*SUC i = 48 + 48*i`;
                  WORD_ADD;WORD_ADD_ASSOC]);;

let HT_TD_C_TABLE = prove
 (`!ctx ds tms prior rs p q pin f rows cap writes s t name rhs.
    ht_aw_live ctx ds tms prior rs p q pin (CONS f rows) 2 cap s /\
    ht_protected writes s t /\
    ALLPAIRS nonoverlapping rs writes /\
    ALLPAIRS nonoverlapping
      [(word_add ctx (word 480),8);(word_add ctx (word 488),8);(word_add ctx (word 456),24)] writes /\
    ht_pins_clear pin (CONS f rows) writes /\
    read (memory :> bytes64 (word_add ctx (word 376))) t = word_add pin (word 48) /\
    read (memory :> bytes64 (word_add ctx (word 384))) t = word(LENGTH rows) ==>
    ht_aw_live ctx (CONS (HDefine name rhs) ds) tms prior rs p q
       (word_add pin (word 48)) rows 2 cap t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_aw_live;ht_ck_tables;ALLPAIRS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FILTER;ht_subset_entry] THEN
  SUBGOAL_THEN `ht_b_directory ctx (CONS (HDefine name rhs) ds) prior rs p 2 s` ASSUME_TAC THENL
   [UNDISCH_TAC `ht_b_directory ctx ds prior rs p 2 s` THEN
    REWRITE_TAC[ht_b_directory;ht_operators;ht_tyops;APPEND];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_TD_C_PINS THEN EXISTS_TAC `f:(int64#byte list)#(int64#int16 list)#int64#int16 list` THEN
    MATCH_MP_TAC HT_PINS_KEEP;
    MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `CONS (word_add ctx (word 456):int64,24) rs`;
    MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `rs:(int64#num)list`] THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_B_DIRECTORY_FOOTPRINT;ALLPAIRS;HT_BIJ_FOOTPRINT]);;

let ht_td_c_clear = new_definition
 `ht_td_c_clear a bs pc layout ind opbase bijbase cap root pins axs vr vectors writes <=>
    ht_td_fixed_clear pc (FST layout) root pins axs vr vectors writes /\
    ALL (nonoverlapping (word_add (FST layout) (word 496),16)) writes /\
    ht_known_clear layout writes /\ ht_pins_clear root pins writes /\
    ALLPAIRS nonoverlapping (ht_td_arrays a bs ind opbase bijbase cap) writes /\
    ALLPAIRS nonoverlapping
      [(word_add (FST layout) (word 480),8);(word_add (FST layout) (word 488),8);
       (word_add (FST layout) (word 456),24)] writes`;;

let ht_td_c_extra_spec =
 `!a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
      ds tys tms db labels name rhs p q pin f rows rs prior old s t writes.
    ht_td_c_clear a bs pc layout ind opbase bijbase size root pins axs vr vectors writes /\
    ht_protected writes s t /\
    ht_td_fixed pc (FST layout) root pins axs symbols vr vectors s /\
    ht_td_required job (FST layout) ds vr vectors s /\ ht_indexed ds /\
    ht_td_manifest root pins ds pin (CONS f rows) /\ SND(FST f) = ht_mf_key name /\
    ht_td_ranges a bs ind opbase bijbase size ds p q rs /\
    ht_known prior old layout tys tms s /\
    ht_aw_live (FST layout) ds tms prior rs p q pin (CONS f rows) 2 size s /\
    read (memory :> bytes64 (word_add (FST layout) (word 376))) t = word_add pin (word 48) /\
    read (memory :> bytes64 (word_add (FST layout) (word 384))) t = word(LENGTH rows) /\
    ht_od_table symbols nc (CONS (name,rhs) (ht_td_env ds)) tms t ==>
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
      (CONS (HDefine name rhs) ds,tys,tms,db,labels,HIntroduce (HDefine name rhs) (ht_defeq name rhs)) t`;;

let ht_td_c_fields = [`p:int64`;`q:int64`;`pin:int64`;
    `f:(int64#byte list)#(int64#int16 list)#int64#int16 list`;mk_var("rows",type_of ht_nm_pins);
    `rs:(int64#num)list`;`prior:num->type->bool`;`old:num->term->bool`];;

let HT_TD_C_EXTRA = prove
 (ht_td_c_extra_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_c_clear] THEN STRIP_TAC THEN
  let w = `writes:(int64#num)list` and s = `s:x86state` in
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_TD_SPAN_CLEAR (CONJ h k)))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_TD_PIN_CLEAR (CONJ h k)))) THEN
  REWRITE_TAC[ht_td_extra;ht_td_book;ht_td_env;ht_td_const;APPEND;HT_TD_LAST_DEFINE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_TD_FIXED_KEEP THEN MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_TD_REQUIRED_MORE THEN MATCH_MP_TAC HT_TD_REQUIRED_KEEP THEN
    MAP_EVERY EXISTS_TAC [s;w] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_MP_TAC HT_INDEXED_DEFINE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC ([`p:int64`;`q:int64`;`word_add pin (word 48):int64`] @ snd(chop_list 4 ht_td_c_fields)) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(INST [`name:string`,`n:string`;`rhs:term`,`t:term`;mk_var("rows",type_of ht_nm_pins),mk_var("rest",type_of ht_nm_pins)]
      (SPEC_ALL HT_TD_MANIFEST_C)) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MATCH_MP_TAC HT_TD_RANGES_C THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_KNOWN_KEEP THEN MAP_EVERY EXISTS_TAC [s;w] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_TD_C_TABLE THEN MAP_EVERY EXISTS_TAC [el 3 ht_td_c_fields;w;s] THEN ASM_REWRITE_TAC[]]);;

let HT_TD_C_STATUS = prove
 (`!pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input tys tms db labels ds name rhs s.
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,NONE) s /\
    read (memory :> bytes64 (word_add (FST layout) (word 392))) s = word 1 ==>
    ht_tg_status (FST layout) ds (HIntroduce (HDefine name rhs) (ht_defeq name rhs)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_TD_SPLIT] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_STASH) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_stash;option_DISTINCT] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_stash`)) THEN
  ASM_REWRITE_TAC[ht_tg_status;LET_DEF;LET_END_DEF] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`name:string`;`rhs:term`;`ht_defeq name rhs`] THEN REFL_TAC);;

let ht_td_c_update_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more ds tys tms db labels name rhs p q pin f rows rs prior old s t writes.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_outer_isolated pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes /\
    ht_sg_clear (FST layout) ptr ws writes /\
    ht_td_c_clear a bs pc layout ind opbase bijbase size root pins axs vr vectors writes /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,NONE) s /\
    ht_protected writes s t /\
    ht_td_fixed pc (FST layout) root pins axs symbols vr vectors s /\
    ht_td_required job (FST layout) ds vr vectors s /\ ht_indexed ds /\
    ht_td_manifest root pins ds pin (CONS f rows) /\ SND(FST f) = ht_mf_key name /\
    ht_td_ranges a bs ind opbase bijbase size ds p q rs /\
    ht_known prior old layout tys tms s /\
    ht_aw_live (FST layout) ds tms prior rs p q pin (CONS f rows) 2 size s /\
    read (memory :> bytes64 (word_add (FST layout) (word 376))) t = word_add pin (word 48) /\
    read (memory :> bytes64 (word_add (FST layout) (word 384))) t = word(LENGTH rows) /\
    read (memory :> bytes64 (word_add (FST layout) (word 392))) t = word 1 /\
    ht_od_table symbols nc (CONS (name,rhs) (ht_td_env ds)) tms t /\
    bytes_loaded t (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded t (word(pc+15185)) ht_opaquegate_mc ==>
    ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       (word_add u (word(2 + LENGTH xs))) more
       (CONS (HDefine name rhs) ds,tys,tms,db,labels,HIntroduce (HDefine name rhs) (ht_defeq name rhs)) t`;;

let ht_td_c_next =
 `(CONS (HDefine name rhs) ds,tys:type list,tms:term list,db:(term list#term)list,
   labels:(num list)list,HIntroduce (HDefine name rhs) (ht_defeq name rhs))`;;

let ht_td_c_tail = butlast(striplist dest_pair ht_td_st) @ [`name:string`;`rhs:term`] @
  ht_td_c_fields @ [`s:x86state`;`t:x86state`];;

let HT_TD_C_UPDATE = prove
 (ht_td_c_update_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_OUTER_SUFFIX (CONJ h k)))) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_TD_RUN_CURSOR (CONJ h k)))) THEN
  let st = `(tys:type list,tms:term list,db:(term list#term)list,labels:(num list)list,NONE:ht_rule option)` in
  MP_TAC(SPECL (ht_td_shared @ [ht_td_next_ptr;`more:byte list`;st;`s:x86state`;`t:x86state`;`writes:(int64#num)list`])
      HT_TD_RUN_KEEP) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MATCH_MP_TAC HT_TD_REENTER THEN ASM_REWRITE_TAC[ht_td_pending] THEN CONJ_TAC THENL
   [MATCH_MP_TAC (SPECL (ht_td_extra_args @ ht_td_c_tail @ [`writes:(int64#num)list`]) HT_TD_C_EXTRA);
    MATCH_MP_TAC (SPECL (ht_td_shared @ [ht_td_next_ptr;`more:byte list`] @ tl(butlast(striplist dest_pair ht_td_st)) @
      [`CONS (HDefine name rhs) ds`;`name:string`;`rhs:term`;`t:x86state`]) HT_TD_C_STATUS)] THEN
  ASM_REWRITE_TAC[]);;
