(* Split and reassemble the physical loop state at a record boundary. *)
needs "../../proof/typed_instance.ml";;
needs "../../proof/outer_view.ml";;

let ht_td_args = fst(strip_forall ht_td_conditional_spec);;
let ht_td_shared = map (fun i -> el i ht_td_args) (2--22);;
let ht_td_ret = `word_sub stack (word 24):int64`;;
let ht_td_call_sp = `word_sub (word_sub stack (word 24)) (word 8):int64`;;
let ht_td_row = [`u:int64`;`input:byte list`;`c:byte`;`xs:byte list`;`more:byte list`];;
let ht_td_next_ptr = `word_add u (word(2 + LENGTH(xs:byte list))):int64`;;
let ht_td_st = `(ds:ht_entry list,tys:type list,tms:term list,db:(term list#term)list,
                 labels:(num list)list,req:ht_request)`;;
let ht_td_active_tm = list_mk_comb(`ht_td_active job`,ht_td_args);;

let HT_TD_CODES_KEEP = prove
 (`!pc ctx stack ds req left s t.
    ht_td_space stack ctx pc /\ ht_protected [(word_sub stack (word 40),40)] s t /\
    ht_td_eof_inputs job pc ctx ds req left s ==> ht_td_eof_inputs job pc ctx ds req left t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_space;ht_td_eof_inputs] THEN STRIP_TAC THEN
  let w = `[(word_sub stack (word 40):int64,40)]` in
  MAP_EVERY (fun q -> MP_TAC(SPECL [q;w;`s:x86state`;`t:x86state`] HT_OUTER_WORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL] THEN NONOVERLAPPING_TAC;DISCH_TAC])
    [`word_add ctx (word 152):int64`;`word_add ctx (word 392):int64`;
     `word_add ctx (word 504):int64`] THEN
  FIRST_ASSUM (ASSUME_TAC o GEN_REWRITE_RULE I [ht_tg_status]) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_tg_status;ht_dr_pending]) THEN
  ASM_REWRITE_TAC[ht_tg_status;ht_dr_pending] THEN CONJ_TAC THEN MATCH_MP_TAC HT_CODE_FRAME THEN
  MAP_EVERY EXISTS_TAC [w;`s:x86state`] THEN ASM_REWRITE_TAC[ALL;fst HT_ANCHOR_EXEC;fst HT_OG_EXEC] THEN
  REWRITE_TAC[WORD_ADD] THEN NONOVERLAPPING_TAC);;

let HT_TD_BOOK_BOUNDS = prove
 (`!a bs layout ind opbase bijbase size root pins ds tys tms s.
    ht_td_book a bs layout ind opbase bijbase size root pins ds tys tms s ==>
    3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64 /\
    read (memory :> bytes64 (word_add (FST layout) (word 464))) s = word(LENGTH(ht_operators ds))`,
  REWRITE_TAC[ht_td_book;ht_aw_live;ht_ck_tables;ht_b_directory] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_RANGES_BOUNDS) THEN ASM_REWRITE_TAC[]);;

let ht_td_reenter_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input ds tys tms db labels req s.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_outer_suffix a bs u input /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,ht_td_pending req) s /\
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,tys,tms,db,labels,req) s /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\ ht_tg_status (FST layout) ds req s ==>
    ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input (ds,tys,tms,db,labels,req) s`;;

let HT_TD_REENTER = prove
 (ht_td_reenter_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_config] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_extra]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_BOOK_BOUNDS) THEN
  ASM_REWRITE_TAC[ht_td_active;ht_td_state;ht_outer_active;ht_td_guard;ht_td_fields] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  MP_TAC(INST [ht_at_ctx,`ctx:int64`;`vr:int64`,`base:int64`;
    `vectors:(int64#int16 list)list`,`vs:(int64#int16 list)list`] (SPEC_ALL HT_TD_REQUIRED_EOF)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN CONJ_TAC THENL
   [EXISTS_TAC `left:(num list)list` THEN MATCH_MP_TAC HT_TD_CODES_KEEP THEN
    MAP_EVERY EXISTS_TAC [`stack:int64`;`s:x86state`];
    MATCH_MP_TAC HT_TD_EXTRA_KEEP THEN MAP_EVERY EXISTS_TAC
      [`s:x86state`;`[(word_sub stack (word 40):int64,40)]`]] THEN ASM_REWRITE_TAC[]);;

let ht_td_arrived = new_definition
 `ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch st s <=>
    ht_full_live (ht_task_policy job) st /\
    ht_drive_region u input pc (word_sub stack (word 24)) /\
    ht_take_record input = SOME(c,xs,more) /\
    ht_td_landing pc (word_sub stack (word 24)) (FST layout) u c xs more watch s /\
    ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors u input st s`;;

let ht_td_open_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch ds tys tms db labels req s.
    ht_td_arrived job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input c xs more watch (ds,tys,tms,db,labels,req) s ==>
    ht_full_live (ht_task_policy job) (ds,tys,tms,db,labels,req) /\ ht_outer_suffix a bs u input /\
    ht_take_record input = SOME(c,xs,more) /\ LENGTH xs < 2 EXP 64 - 1 /\
    ht_td_landing pc (word_sub stack (word 24)) (FST layout) u c xs more watch s /\
    ht_td_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y ptr ws
       u input (tys,tms,db,labels,ht_td_pending req) s /\
    ht_td_extra job a bs pc layout ind opbase bijbase size root pins axs symbols nc vr vectors
       (ds,tys,tms,db,labels,req) s /\
    ht_drive_saved stack ra b x y s /\ bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded s (word(pc+18763)) ht_typedgate_mc /\
    ht_late_at pc (val c) (read (memory :> bytes64 (word_add (FST layout) (word 392))) s) s /\ read RDX s = word(val c) /\
    ht_tg_decode (ht_td_sp watch (word_sub stack (word 24))) (ht_td_ra watch pc)
       (FST layout) classes (word_add u (word 1)) xs s /\
    read (memory :> bytes64 (word_add (FST layout) (word 464))) s = word(LENGTH(ht_operators ds)) /\
    ht_tg_status (FST layout) ds req s /\ 3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64`;;

let HT_TD_OPEN = prove
 (ht_td_open_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_arrived;ht_td_active;ht_td_state;ht_outer_active] THEN
  STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_td_fields;ht_td_eof_inputs] o MATCH_MP HT_TD_NOW) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_landing]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_extra]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_fixed]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_BOOK_BOUNDS) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HT_TD_SPLIT]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HT_OUTER_VIEW]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_outer_base;ht_static;ht_ev_save] o
    check (fun h -> fst(strip_comb(concl h)) = `ht_outer_base`)) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
     STRIP_ASSUME_TAC(MATCH_MP HT_OUTER_CURSOR (CONJ h k)))) THEN
  ASM_REWRITE_TAC[ht_tg_decode]);;

let HT_TD_UNWATCHED = prove
 (`!pc stack ctx u c xs more watch s.
    ht_td_landing pc stack ctx u c xs more watch s /\ ~(val c = 116 \/ val c = 67)
    ==> ~watch`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_landing;ht_an_watch] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(word(val(c:byte)):int64 = word 116 \/ word(val c):int64 = word 67)` MP_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_64] THEN
    MP_TAC(ISPEC `c:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    DISCH_TAC THEN SUBGOAL_THEN `val(c:byte) < 2 EXP 64` ASSUME_TAC THENL
     [MP_TAC(ARITH_RULE `2 EXP 8 < 2 EXP 64`) THEN ASM_ARITH_TAC;ASM_SIMP_TAC[MOD_LT;ARITH]];
    MESON_TAC[]]);;

let HT_TD_PLACE = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors ==>
    ht_place layout pc (word_sub stack (word 24)) classes`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_config;ht_sg_layout;ht_ev_layout;ht_ev_place;ht_suite_layout;
    ht_queue_boot;ht_boot;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_TD_OG_NEED = prove
 (`!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u input st s k.
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors u input st s /\
    ~(k = 102) /\ ~(k = 70) /\ ~(k = 83) ==>
    ?post. ht_og_need k (FST layout) post s`,
  REPLICATE_TAC (length ht_td_args + 2) GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM;ht_td_active;ht_td_state;ht_outer_active;HT_TD_SPLIT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_TD_PLACE) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OUTER_STASH) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    let th = MATCH_MP HT_OUTER_READY (CONJ h k) in
    let terms = el 1 (snd(strip_comb(concl th))) in
    ASSUME_TAC th THEN EXISTS_TAC (vsubst [terms,`tms:term list`]
      `([]:type list,tms:term list,[]:(term list#term)list,[]:(num list)list,NONE:ht_rule option)`))) THEN
  ASM_REWRITE_TAC[ht_og_need]);;

let ht_td_returned = new_definition
 `ht_td_returned pc stack ctx keep u tail s <=>
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_drive_resume u tail pc stack ctx (read RAX s) s /\ keep s`;;

let ht_td_report_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
       u c xs more st tail s.
    ht_drive_mc = ht_typeddrive_mc /\
    ht_td_config job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors /\
    ~(val c = 102) /\ ~(val c = 70) /\ ~(val c = 83) /\
    ht_ax_tail (val c) xs more tail /\
    ht_td_returned pc (word_sub stack (word 24)) (FST layout) (ht_drive_saved stack ra b x y)
      (ht_ax_cursor (val c) xs (word_add u (word(2 + LENGTH xs)))) tail s /\
    (~(read RAX s = word 0) ==>
       read (memory :> bytes64 (word_add (FST layout) (word 400))) s = word(val c) /\
       ?st'. ht_td_step (ht_task_policy job) (CONS (val c) (MAP val xs)) st = SOME st' /\
          ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
           ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors
          (ht_ax_cursor (val c) xs (word_add u (word(2 + LENGTH xs)))) tail st' s)
    ==> eventually x86 (ht_td_after job pc (word_sub stack (word 24)) (FST layout)
      (ht_td_active job a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
         ra b x y ptr ws ind opbase bijbase size root pins axs symbols nc vr vectors)
      (ht_drive_saved stack ra b x y) u c xs more st) s`;;

let HT_TD_REPORT = prove
 (ht_td_report_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_returned] THEN
  DISCH_THEN (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS h)) THEN
  ASM_CASES_TAC `read RAX s = word 0` THENL
   [MATCH_MP_TAC HT_TD_REJECT THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_drive_resume;ASSUME `ht_drive_mc = ht_typeddrive_mc`]) THEN
    ASM_REWRITE_TAC[ht_td_failed];ALL_TAC] THEN
  FIRST_X_ASSUM (fun h -> STRIP_ASSUME_TAC(MATCH_MP h (ASSUME `~(read RAX s = word 0)`))) THEN
  let next = mk_comb(mk_comb(mk_comb(`ht_ax_cursor`,`val(c:byte)`),`xs:byte list`),ht_td_next_ptr) in
  MP_TAC(SPECL (ht_td_args @ [next;`tail:byte list`;mk_var("st'",type_of ht_td_st);
    `s:x86state`;`val(c:byte)`]) HT_TD_OG_NEED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MATCH_MP_TAC HT_TD_POST_ACCEPT THEN MAP_EVERY EXISTS_TAC
    [`tail:byte list`;`post:type list#term list#(term list#term)list#(num list)list#ht_rule option`;
     `read RAX s`] THEN
  ASM_REWRITE_TAC[ht_td_active;HT_TD_SAME] THEN DISCH_TAC THEN
  EXISTS_TAC (mk_var("st'",type_of ht_td_st)) THEN ASM_REWRITE_TAC[GSYM ht_td_active]);;

let ht_td_exit_clear = new_definition
 `ht_td_exit_clear a bs pc stack writes <=>
    ALL (nonoverlapping (word pc,LENGTH ht_drive_mc)) writes /\
    ALL (nonoverlapping (word(pc+15185),3578)) writes /\
    ALL (nonoverlapping (word(pc+25720),147)) writes /\
    ALL (nonoverlapping (word_sub stack (word 24),32)) writes /\
    ALL (nonoverlapping (a,LENGTH(bs:byte list))) writes`;;

let ht_td_back_spec =
 `!a bs pc stack ctx ra b x y writes u input c xs more watch s t.
    ht_td_exit_clear a bs pc stack writes /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    ht_td_landing pc (word_sub stack (word 24)) ctx u c xs more watch s /\
    bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    ht_drive_saved stack ra b x y s /\
    read RIP t = word(pc+54) /\ read RSP t = word_sub stack (word 24) /\
    ht_claim_regs s t /\ ht_protected writes s t ==>
    ht_td_returned pc (word_sub stack (word 24)) ctx (ht_drive_saved stack ra b x y)
      (word_add u (word(2 + LENGTH xs))) more t /\
    bytes_loaded t (word(pc+25720)) ht_anchor_mc`;;

let ht_td_back_tac landing =
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_exit_clear;landing;ht_claim_regs;
    ht_td_returned;ht_drive_resume] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  let ws = `writes:(int64#num)list` and s = `s:x86state` in
  REPEAT CONJ_TAC THENL
   [ALL_TAC;ALL_TAC;
    MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [ws;s] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_OUTER_PART THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OUTER_SUFFIX THEN MAP_EVERY EXISTS_TAC
      [`input:byte list`;`c:byte`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_SAVED THEN MAP_EVERY EXISTS_TAC [ws;s] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC HT_CODE_FRAME THEN MAP_EVERY EXISTS_TAC [ws;s] THEN
  ASM_REWRITE_TAC[fst HT_OG_EXEC;fst HT_ANCHOR_EXEC];;

let HT_TD_BACK = prove (ht_td_back_spec,ht_td_back_tac ht_td_landing);;

let ht_td_call_args = ht_td_args @ ht_td_row @ [`watch:bool`] @ striplist dest_pair ht_td_st @ [`s:x86state`];;
let ht_td_back_args writes =
  [`a:int64`;`bs:byte list`;`pc:num`;`stack:int64`;ht_at_ctx;`ra:int64`;`b:int64`;`x:int64`;
   `y:int64`;writes] @ ht_td_row @ [`watch:bool`;`s:x86state`;`t:x86state`];;

let ht_td_report_args tail =
  ht_td_args @ [`u:int64`;`c:byte`;`xs:byte list`;`more:byte list`;ht_td_st;tail;`t:x86state`];;
