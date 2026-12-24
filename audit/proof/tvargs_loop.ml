(* The accumulator is newest first, like ht_arena. One successful
   iteration prepends exactly the ID of the head parameter. *)
needs "../../proof/tvargs_frame.ml";;

let ht_va_next = new_definition
 `ht_va_next pc stack ra arr n ctx nb tb names types ks vs row acc s <=>
    ht_va_site pc stack ra arr n ctx nb tb names types ks s /\
    ht_va_source stack arr n vs row s /\ ht_arena arr acc s /\
    read RIP s = word(pc+6) /\ read RSP s = stack /\ read RBX s = ctx /\
    read RBP s = arr /\ read R12 s = word n /\ read R14 s = row /\
    read R15 s = word(LENGTH acc)`;;

let ht_va_bad = new_definition
 `ht_va_bad stack ra s <=>
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0`;;

let ht_va_row_spec =
 `!pc stack ra arr n ctx nb tb names types ks h vs row acc.
    ht_va_room pc stack arr n /\ LENGTH acc + SUC(LENGTH vs) = n ==>
    ensures x86
     (ht_va_next pc stack ra arr n ctx nb tb names types ks (CONS h vs) row acc)
     (\s. ht_va_bad stack ra s \/
          ?i. types i (Tyvar h) /\
              ht_va_next pc stack ra arr n ctx nb tb names types ks vs
                        (word_add row (word 16)) (CONS (word i) acc) s)
     (ht_va_frame stack arr n)`;;

let ht_va_params =
 [`pc:num`;`stack:int64`;`ra:int64`;`arr:int64`;`n:num`;`ctx:int64`;`nb:int64`;`tb:int64`;
  `names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`];;

let ht_va_follow t =
  MP_TAC(SPECL (ht_va_params @ [`s:x86state`;t]) HT_VA_SITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN (fun h ->
   ASSUME_TAC h THEN STRIP_ASSUME_TAC (MATCH_MP HT_VA_READ h))];;

let ht_va_keep h =
  ASSUME_TAC h THEN STRIP_ASSUME_TAC(REWRITE_RULE[ht_chn_regs;ht_claim_regs] h);;

let ht_va_after from st =
  SUBGOAL_THEN (list_mk_comb(`ht_va_frame`,[`stack:int64`;`arr:int64`;`n:num`;`s:x86state`;st]))
    ASSUME_TAC THENL
   [MATCH_MP_TAC HT_VA_TRANS THEN EXISTS_TAC from THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_VA_STATIC THEN ASM_REWRITE_TAC[ht_chn_regs];ALL_TAC];;

let HT_VA_ROW = prove
 (ht_va_row_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ht_va_next]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_VA_READ) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_va_writes;ALL] o GEN_REWRITE_RULE I [ht_va_room]) THEN
  SUBGOAL_THEN `LENGTH(acc:int64 list) < n /\ n < 2 EXP 64 /\ LENGTH acc < 2 EXP 64`
   STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  let head t = MP_TAC(SPECL [`stack:int64`;`arr:int64`;`n:num`;`h:string`;`vs:string list`;
    `row:int64`;`s:x86state`;t] HT_VA_HEAD) in
  head `s:x86state` THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ht_va_frame;ht_claim_regs;ht_protected];STRIP_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`stack:int64`;`ctx:int64`;`nb:int64`;`tb:int64`;`LENGTH(ks:int64 list)`;
     `row:int64`;`a:int64`;`LENGTH(bs:byte list)`;`LENGTH(acc:int64 list)`;`n:num`] HT_VA_PUSH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP (SPECL [`stack:int64`;`arr:int64`;`n:num`] HT_VA_PUSH_FRAME)) THEN
  FIRST_ASSUM (ht_va_keep o MATCH_MP HT_VA_PUSH_KEEP) THEN
  ht_va_follow `t:x86state` THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_VA_FIND_BYTES) THEN
  head `t:x86state` THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL [`pc+64`;`word_sub stack (word 8):int64`;`word(pc+34):int64`;
    `nb:int64`;`tb:int64`;`names:num->string->bool`;`types:num->type->bool`;`ks:int64 list`;
    `a':int64`;`bs':byte list`;`h:string`] HT_TVFIND_MACHINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (fun h ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[WORD_RULE `word_add (word_sub x y) y = x`] h)))
    ht_va_keep) THEN
  ht_va_after `t:x86state` `u:x86state` THEN ht_va_follow `u:x86state` THEN
  ASM_CASES_TAC `read RAX u = word 0` THENL
   [HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`] HT_VA_BAD) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `v:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (ht_va_keep o MATCH_MP HT_VA_EXIT_KEEP)) THEN
    ht_va_after `u:x86state` `v:x86state` THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_va_bad];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`;`row:int64`;`arr:int64`;`LENGTH(acc:int64 list)`;`read RAX u`] HT_VA_PUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN FIRST_ASSUM (ht_va_keep o MATCH_MP HT_VA_PUT_KEEP) THEN
  SUBGOAL_THEN `ht_va_frame stack arr n s v` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_VA_TRANS THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_VA_PUT_FRAME THEN EXISTS_TAC `LENGTH(acc:int64 list)` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ht_va_follow `v:x86state` THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  EXISTS_TAC `val(read RAX u)` THEN ASM_REWRITE_TAC[ht_va_next;WORD_VAL;LENGTH] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    MATCH_MP_TAC HT_VA_TAIL THEN MAP_EVERY EXISTS_TAC [`h:string`;`s:x86state`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_VA_APPEND THEN MAP_EVERY EXISTS_TAC
     [`pc:num`;`stack:int64`;`n:num`;`s:x86state`;`t:x86state`;`u:x86state`] THEN ASM_REWRITE_TAC[]]);;

let ht_va_result = new_definition
 `ht_va_result stack ra arr n types vs acc s <=>
    ht_va_bad stack ra s \/
    read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 1 /\
    read RCX s = word 0 /\ read R11 s = word n /\
    ?xs:(num#type)list.
      MAP SND xs = MAP Tyvar vs /\ ALL (\p. types (FST p) (SND p)) xs /\
      ht_arena arr (APPEND (MAP (\p. word(FST p)) (REVERSE xs)) acc) s`;;

let HT_VA_CONS = prove
 (`!stack ra arr n types v vs i acc s.
    types i (Tyvar v) /\ ht_va_result stack ra arr n types vs (CONS (word i) acc) s ==>
    ht_va_result stack ra arr n types (CONS v vs) acc s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_va_result] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN EXISTS_TAC `CONS (i:num,Tyvar v) xs` THEN
  ASM_REWRITE_TAC[MAP;SND;FST;ALL;REVERSE;MAP_APPEND;GSYM APPEND_ASSOC;APPEND]);;

let ht_va_loop_spec =
 `!vs pc stack ra arr n ctx nb tb names types ks row acc.
    ht_va_room pc stack arr n /\ LENGTH acc + LENGTH vs = n ==>
    ensures x86
      (ht_va_next pc stack ra arr n ctx nb tb names types ks vs row acc)
      (ht_va_result stack ra arr n types vs acc)
      (ht_va_frame stack arr n)`;;

let HT_VA_LOOP = prove
 (ht_va_loop_spec,
  LIST_INDUCT_TAC THENL [ALL_TAC;FIRST_X_ASSUM (LABEL_TAC "prev")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;LENGTH;ADD_CLAUSES] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN DISCH_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_va_next]) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_VA_READ) THEN
    HT_CHAIN_TAC(SPECL [`pc:num`;`stack:int64`;`ra:int64`;`n:num`] HT_VA_DONE) THENL
     [ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `u:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (ht_va_keep o MATCH_MP HT_VA_EXIT_KEEP)) THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ht_va_result] THEN DISJ2_TAC THEN EXISTS_TAC `[]:(num#type)list` THEN
      REWRITE_TAC[MAP;ALL;REVERSE;APPEND;ht_arena;READ_COMPONENT_COMPOSE] THEN
      REWRITE_TAC[ASSUME `read memory u = read memory s`] THEN
      REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;GSYM ht_arena] THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC HT_VA_STATIC THEN ASM_REWRITE_TAC[ht_chn_regs]];ALL_TAC] THEN
  MP_TAC(SPECL (ht_va_params @ [`h:string`;`t:string list`;`row:int64`;`acc:int64 list`]) HT_VA_ROW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ADD_CLAUSES];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[ht_va_result];ALL_TAC] THEN
  REMOVE_THEN "prev" (MP_TAC o SPECL (ht_va_params @
    [`word_add row (word 16):int64`;`CONS (word i:int64) acc`])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH;ADD_CLAUSES];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `v:x86state` THEN STRIP_TAC THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_VA_CONS THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_VA_TRANS THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[]]);;

let ht_tvargs_spec =
 `!pc stack ra arr ctx nb tb names types ks vs row a xs.
    ht_va_room pc stack arr (LENGTH vs) /\ LENGTH xs < 2 EXP 64 /\
    ALLPAIRS nonoverlapping [(a,LENGTH xs);(row,16*LENGTH vs)] (ht_va_writes stack arr (LENGTH vs))
    ==> ensures x86
      (\s. ht_va_site pc stack ra arr (LENGTH vs) ctx nb tb names types ks s /\
           ht_ds_rows a xs vs row s /\ read RIP s = word pc /\ read RSP s = stack /\
           read RBX s = ctx /\ read RBP s = arr /\ read R12 s = word(LENGTH vs) /\ read R13 s = row)
      (ht_va_result stack ra arr (LENGTH vs) types vs [])
      (ht_va_frame stack arr (LENGTH vs))`;;

let HT_TVARGS_MACHINE = prove
 (ht_tvargs_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_VA_READ) THEN
  HT_CHAIN_TAC(SPECL [`pc:num`;`row:int64`] HT_VA_OPEN) THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (ht_va_keep o MATCH_MP HT_VA_OPEN_KEEP)) THEN
  SUBGOAL_THEN `ht_va_frame stack arr (LENGTH(vs:string list)) s t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ht_va_frame;ht_claim_regs;ht_protected;READ_COMPONENT_COMPOSE];ALL_TAC] THEN
  MP_TAC(SPECL (`vs:string list`::map (vsubst [`LENGTH(vs:string list)`,`n:num`]) ht_va_params @
    [`row:int64`;`[]:int64 list`]) HT_VA_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH;ADD_CLAUSES];DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[ht_va_next;LENGTH;ht_arena;LT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_VA_SITE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HT_VA_ROWS THEN MAP_EVERY EXISTS_TAC [`a:int64`;`xs:byte list`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_FRAME THEN
      MAP_EVERY EXISTS_TAC [`[(a:int64,LENGTH(xs:byte list));(row:int64,16*LENGTH(vs:string list))]`;
       `ht_va_writes stack arr (LENGTH(vs:string list))`;`s:x86state`] THEN
      ASM_REWRITE_TAC[HT_DS_ROWS_FOOTPRINT;ht_protected;READ_COMPONENT_COMPOSE]];
    ALL_TAC] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_VA_TRANS THEN EXISTS_TAC `t:x86state` THEN ASM_REWRITE_TAC[]);;
