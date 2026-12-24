(* The two qualified declarations and the two definition handlers
   return to the same guard. Even failed handlers have to preserve
   the tail of the input, the driver code and the saved registers. *)
needs "../../proof/outer_join.ml";;
needs "../../proof/outer_var.ml";;

let ht_outer_exit_clear = new_definition
 `ht_outer_exit_clear a bs pc stack writes <=>
    ALL (nonoverlapping (word pc,LENGTH ht_drive_mc)) writes /\
    ALL (nonoverlapping (word(pc+15185),3578)) writes /\
    ALL (nonoverlapping (word_sub stack (word 24),32)) writes /\
    ALL (nonoverlapping (a,LENGTH(bs:byte list))) writes`;;

let ht_outer_restore_spec =
 `!a bs pc stack ctx ra b x y writes v tail s t.
    ht_outer_exit_clear a bs pc stack writes /\
    ht_outer_suffix a bs v tail /\ ht_input s v tail /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded s (word pc) ht_drive_mc /\
    ht_drive_saved stack ra b x y s /\
    read RIP t = word(pc+54) /\ read RSP t = word_sub stack (word 24) /\
    read RBX t = ctx /\ read R12 t = v /\ read R13 t = word(LENGTH tail) /\ ht_protected writes s t ==>
    bytes_loaded t (word(pc+15185)) ht_opaquegate_mc /\
    ht_drive_resume v tail pc (word_sub stack (word 24))
      ctx (read RAX t) t /\ ht_drive_saved stack ra b x y t`;;

let HT_OUTER_RESTORE = prove
 (ht_outer_restore_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_exit_clear;ht_outer_landing;ht_claim_regs;ht_drive_resume] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ALL_TAC;ALL_TAC;
    MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OUTER_PART THEN
    MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_SAVED THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[]] THEN REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[fst HT_OG_EXEC;ht_input;GSYM bytes_loaded]);;

let ht_outer_back_spec =
 `!a bs pc stack ctx ra b x y writes u input c xs more fresh s t.
    ht_outer_exit_clear a bs pc stack writes /\
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_outer_landing u c xs more pc (word_sub stack (word 24)) ctx fresh s /\
    ht_drive_saved stack ra b x y s /\
    read RIP t = word(pc+54) /\ read RSP t = word_sub stack (word 24) /\
    ht_claim_regs s t /\ ht_protected writes s t ==>
    bytes_loaded t (word(pc+15185)) ht_opaquegate_mc /\
    ht_drive_resume (word_add u (word(2 + LENGTH xs))) more pc (word_sub stack (word 24))
      ctx (read RAX t) t /\ ht_drive_saved stack ra b x y t`;;

let HT_OUTER_BACK = prove
 (ht_outer_back_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_exit_clear;ht_outer_landing;ht_claim_regs;ht_drive_resume] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ALL_TAC;ALL_TAC;
    MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OUTER_PART THEN
    MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_OUTER_SUFFIX THEN MAP_EVERY EXISTS_TAC [`input:byte list`;`c:byte`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_SAVED THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[]] THEN REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[fst HT_OG_EXEC;ht_input;GSYM bytes_loaded]);;

let ht_outer_row = [`u:int64`;`input:byte list`;`c:byte`;`xs:byte list`;`more:byte list`];;

let ht_outer_back_args writes =
  [`a:int64`;`bs:byte list`;`pc:num`;`stack:int64`;ht_t_ctx;`ra:int64`;`b:int64`;`x:int64`;`y:int64`;
   writes] @ ht_outer_row @ [`fresh:bool`;`s:x86state`;`t:x86state`];;

let ht_outer_permit_spec =
 `!pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
    u xs k args st env rest fresh tys tms db ns pending z s.
    (k = 100 \/ k = 99 \/ k = 67 \/ k = 116 \/ k = 88) /\
    ht_place layout pc (word_sub stack (word 24)) classes /\
    ht_fp_progress whole env rest /\
    ht_drive_resume u xs pc (word_sub stack (word 24)) (FST layout) z s /\
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs (tys,tms,db,ns,pending) s /\
    ht_outer_extra pc (FST layout) root pins ptr ws axs symbols nc env rest fresh tms (SOME k) s /\
    ht_ax_step (ht_xa_allow axs) (CONS k args) st = SOME (env,fresh,tys,tms,db,ns,pending) ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u xs (CONS k args) st) s`;;

let HT_OUTER_PERMIT = prove
 (ht_outer_permit_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kind") STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OUTER_STASH) THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun d -> ASSUME_TAC(MATCH_MP HT_OUTER_READY (CONJ p d)))) THEN
  MATCH_MP_TAC HT_OUTER_ACCEPT THEN
  MAP_EVERY EXISTS_TAC ([`env:(string#term)list`;`rest:(string#term option)list`;`fresh:bool`] @
     striplist dest_pair ht_outer_st @ [`k:num`;`z:int64`]) THEN
  ASM_REWRITE_TAC[ht_og_need] THEN REMOVE_THEN "kind" MP_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH]);;

let ht_outer_pass_spec =
 `!pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
    u xs k args st env rest fresh tys tms db ns pending z s.
    (k = 100 \/ k = 99 \/ k = 67 \/ k = 116) /\
    ht_place layout pc (word_sub stack (word 24)) classes /\
    ht_fp_progress whole env rest /\
    ht_drive_resume u xs pc (word_sub stack (word 24)) (FST layout) z s /\
    ht_outer_plain pc stack layout classes cells ends room limit pool base cap lb lc lh ids ra b x y u xs (tys,tms,db,ns,pending) s /\
    ht_outer_extra pc (FST layout) root pins ptr ws axs symbols nc env rest fresh tms (SOME k) s /\
    ht_opaque_advance (CONS k args) st = SOME (env,fresh,tys,tms,db,ns,pending) ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u xs (CONS k args) st) s`;;

let HT_OUTER_PASS = prove
 (ht_outer_pass_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kind") STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OUTER_STASH) THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun d -> ASSUME_TAC(MATCH_MP HT_OUTER_READY (CONJ p d)))) THEN
  MATCH_MP_TAC HT_OUTER_ACCEPT THEN
  MAP_EVERY EXISTS_TAC ([`env:(string#term)list`;`rest:(string#term option)list`;`fresh:bool`] @
     striplist dest_pair ht_outer_st @ [`k:num`;`z:int64`]) THEN
  ASM_REWRITE_TAC[ht_og_need] THEN REMOVE_THEN "kind" MP_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH;ht_ax_step;HD;NOT_CONS_NIL]);;
