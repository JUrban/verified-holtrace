(* The remaining extension handlers start with the actual dispatch
   result. Retain the suffix relation so they may use the separation
   of the original input from their scratch and storage regions. *)
needs "../../proof/outer_access.ml";;

let ht_outer_suffix = new_definition
 `ht_outer_suffix a bs u input <=>
    ?pre. bs:byte list = APPEND pre input /\ u:int64 = word_add a (word(LENGTH pre))`;;

let HT_OUTER_SUFFIX = prove
 (`!a bs u input c xs more.
    ht_outer_suffix a bs u input /\ ht_take_record input = SOME(c,xs,more) ==>
    ht_outer_suffix a bs (word_add u (word(2 + LENGTH xs))) more`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_suffix;HT_TAKE_RECORD;HT_TAKE_LINE] THEN
  STRIP_TAC THEN EXISTS_TAC `APPEND pre (CONS c (APPEND xs [word 10])):byte list` THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;LENGTH_APPEND;LENGTH;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let HT_OUTER_PART = prove
 (`!a bs u input areas.
    ht_outer_suffix a bs u input /\ ALL (nonoverlapping (a,LENGTH bs)) areas ==>
    ALL (nonoverlapping (u,LENGTH input)) areas`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_suffix] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `LENGTH(bs:byte list)` THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LE_REFL] THEN ASM_REWRITE_TAC[GSYM LENGTH_APPEND]);;

let ht_outer_special = new_definition
 `ht_outer_special k fresh <=>
    k = 100 \/ k = 99 \/ k = 67 \/ k = 116 /\ fresh`;;

let ht_outer_arrived = new_definition
 `ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s <=>
    ht_ledger (ht_xa_allow axs) (env,fresh,tys,tms,db,ns,pending) /\ ht_fp_progress whole env rest /\
    ht_drive_region u input pc (word_sub stack (word 24)) /\
    ht_take_record input = SOME(c,xs,more) /\
    ht_outer_landing u c xs more pc (word_sub stack (word 24)) (FST layout) fresh s /\
    ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest
      (if val c = 67 then fresh else ht_outer_flag (val c) fresh) tms (SOME(val c)) u input (tys,tms,db,ns,pending) s`;;

let ht_outer_cases = new_definition
 `ht_outer_cases a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal <=>
    !u input c xs more env rest fresh tys tms db ns pending s.
      ht_outer_suffix a bs u input /\
      ht_outer_special (val c) fresh /\
      ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s ==>
      eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) s`;;

let ht_outer_regular_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ~(val c = 88) /\ ~(ht_outer_special (val c) fresh) /\
    ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) s`;;

let HT_OUTER_NORMAL = prove
 (ht_outer_regular_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_special;ht_outer_arrived;ht_ledger;
    DE_MORGAN_THM;TAUT `~x \/ y <=> (x ==> y)`] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_OUTER_ORDINARY THEN
  MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`goal:term`;`input:byte list`;`rest:(string#term option)list`] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~(val(c:byte) = 67)`]) THEN
  ASM_REWRITE_TAC[ASSUME `~(val(c:byte) = 67)`] THEN MATCH_MP_TAC HT_OUTER_REGULAR THEN EXISTS_TAC `fresh:bool` THEN ASM_REWRITE_TAC[ASSUME `~(val(c:byte) = 67)`]);;

let ht_outer_handle_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env fresh tys tms db ns pending s.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_access pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_outer_changes (FST layout)) /\
    ht_outer_cases a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal /\
    ~(val c = 88) /\ ht_outer_suffix a bs u input /\ ht_ledger (ht_xa_allow axs) (env,fresh,tys,tms,db,ns,pending) /\
    ht_drive_region u input pc (word_sub stack (word 24)) /\
    ht_take_record input = SOME(c,xs,more) /\
    ht_outer_route u pc (word_sub stack (word 24)) (FST layout) (SOME(c,xs,more)) s /\
    ht_outer_state pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole u input (env,fresh,tys,tms,db,ns,pending) s ==>
    eventually x86 (ht_outer_after pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole (word_add u (word(2 + LENGTH xs))) more
       (CONS (val c) (MAP val xs)) (env,fresh,tys,tms,db,ns,pending)) s`;;

let HT_OUTER_HANDLE = prove
 (ht_outer_handle_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_state] THEN STRIP_TAC THEN
  let row = [`u:int64`;`input:byte list`;`c:byte`;`xs:byte list`;`more:byte list`] in
  let fields = [`env:(string#term)list`;`rest:(string#term option)list`;`fresh:bool`] @ striplist dest_pair ht_outer_st in
  MP_TAC(SPECL ((tl(tl ht_outer_params)) @ fields @ row) HT_OUTER_DISPATCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_OUTER_PART THEN
    MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ASM_CASES_TAC `ht_outer_special (val(c:byte)) fresh` THENL
   [FIRST_ASSUM (fun h -> MATCH_MP_TAC(SPECL (row @ fields @ [`t:x86state`])
      (REWRITE_RULE[ht_outer_cases] h)));
    MATCH_MP_TAC (SPECL (ht_outer_args @ row @ fields @ [`t:x86state`]) HT_OUTER_NORMAL)] THEN
  ASM_REWRITE_TAC[ht_outer_arrived]);;
