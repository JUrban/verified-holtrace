(* The driver's declaration branch. Auxiliary inference state may refer
   to declarations by absolute slot numbers, stable under append. *)
needs "../outer-proof/room.ml";;

let ht_ready = new_definition
 `ht_ready pc stack layout classes aux keep a bs (us,vs,db,ns,pending) s <=>
    ht_cursor layout stack a bs /\ ht_static pc classes s /\
    read (memory :> bytes64 (word_add (FST layout) (word 144))) s = classes /\
    ht_decls layout us vs s /\ keep s /\
    aux (a,bs,us,vs,db:(term list#term)list,ns:(num list)list,pending:ht_rule option) s`;;

(* The caller can choose a lower bound before the declaration executes.
   This permits a projection cache to mention IDs from the existing DAG. *)
let ht_advances = new_definition
 `ht_advances layout stack aux <=>
    !st bs c xs rest a s.
      ht_declaration_opcode (val c) /\ ht_take_record bs = SOME(c,xs,rest) /\
      ht_decls layout (FST st) (FST(SND st)) s /\ aux (a:int64,bs,st) s ==>
      ?prior old.
        ht_known prior old layout (FST st) (FST(SND st)) s /\
        !st' t. ht_wrapper_frame layout (word_sub stack (word 8)) s t /\
                ht_advance (CONS (val c) (MAP val xs)) st = SOME st' /\
                ht_known prior old layout (FST st') (FST(SND st')) t
                ==> aux (word_add a (word(2 + LENGTH xs)),rest,st') t`;;

let HT_ADVANCES_PLAIN = prove
 (`!layout stack aux.
    (!s t. ht_wrapper_frame layout (word_sub stack (word 8)) s t ==>
       !st bs c xs rest st' a.
          ht_declaration_opcode (val c) /\ ht_take_record bs = SOME(c,xs,rest) /\
          ht_advance (CONS (val c) (MAP val xs)) st = SOME st' /\ aux (a:int64,bs,st) s
          ==> aux (word_add a (word(2 + LENGTH xs)),rest,st') t)
    ==> ht_advances layout stack aux`,
  REWRITE_TAC[ht_advances] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`\i:num x:type. F`;`\i:num x:term. F`] THEN
  ASM_REWRITE_TAC[HT_KNOWN_EMPTY] THEN ASM_MESON_TAC[]);;

let ht_aux_frame = new_definition
 `ht_aux_frame layout stack aux keep <=>
    ht_advances layout stack aux /\
    (!s t. ht_wrapper_frame layout (word_sub stack (word 8)) s t ==> keep s ==> keep t) /\
    (!s t. ht_drive_frame stack s t ==>
       (keep s ==> keep t) /\ (!st. aux st s ==> aux st t))`;;

let HT_READY_PARTS = prove
 (`!pc stack layout classes aux keep a bs st s.
    ht_ready pc stack layout classes aux keep a bs st s <=>
    ht_cursor layout stack a bs /\ ht_static pc classes s /\
    read (memory :> bytes64 (word_add (FST layout) (word 144))) s = classes /\
    ht_decls layout (FST st) (FST(SND st)) s /\ keep s /\ aux (a,bs,st) s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_ready;FST;SND]);;

let HT_DECL_INPUT = prove
 (`!pc stack layout classes aux keep st a bs c xs rest s t.
    ht_place layout pc stack classes /\ ht_aux_frame layout stack aux keep /\
    ht_ready pc stack layout classes aux keep a bs st s /\
    ht_take_record bs = SOME(c,xs,rest) /\
    ht_drive_route a pc stack (FST layout) (SOME(c,xs,rest)) s /\
    ht_wrapper_frame layout (word_sub stack (word 8)) s t /\
    read RIP t = word(pc+54) /\ read RSP t = stack
    ==> ht_drive_resume (word_add a (word(2 + LENGTH xs))) rest pc stack (FST layout) (read RAX t) t /\
        keep t /\ ht_static pc classes t /\
        read (memory :> bytes64 (word_add (FST layout) (word 144))) t = classes /\
        ht_cursor layout stack (word_add a (word(2 + LENGTH xs))) rest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_WRAPPER_PROTECTED) THEN
  UNDISCH_TAC `ht_ready pc stack layout classes aux keep a bs st s` THEN
  REWRITE_TAC[HT_READY_PARTS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_cursor layout stack (word_add a (word(2 + LENGTH (xs:byte list)))) rest`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> FIRST_ASSUM(fun h ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP HT_CURSOR_RECORD (CONJ th h)))));ALL_TAC] THEN
  SUBGOAL_THEN `ht_static pc classes t` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_KEEP_STATIC THEN EXISTS_TAC `ht_scratch layout stack` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_place];ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add (FST (layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num)) (word 144))) t = classes`
     ASSUME_TAC THENL
   [MP_TAC(SPECL [`layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num`;`stack:int64`;`s:x86state`;`t:x86state`;`pc:num`;`classes:int64`]
       HT_WRAPPER_TABLE) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;ASM_MESON_TAC[ht_aux_frame]] THEN
  UNDISCH_TAC `ht_drive_route a pc stack (FST (layout:int64#int64#num#int64#int64#num#int64#int64#num#int64#num#int64#int64#num)) (SOME(c,xs,rest)) s` THEN
  REWRITE_TAC[ht_drive_route;ht_drive_call;FST;SND] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV (SPEC_ALL ht_wrapper_frame))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV (SPEC_ALL ht_static)) o
    check (fun th -> concl th = `ht_static pc classes t`)) THEN
  ASM_REWRITE_TAC[ht_drive_resume] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [`ht_scratch layout stack`;`s:x86state`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ht_cursor]);;

let ht_decl_handler_spec =
 `!pc stack layout classes aux keep.
    ht_place layout pc stack classes /\ ht_aux_frame layout stack aux keep ==>
    !st bs a c xs rest.
      ht_declaration_opcode (val c) /\ ht_take_record bs = SOME(c,xs,rest)
      ==> hoare x86
       (\s. ht_drive_route a pc stack (FST layout) (SOME(c,xs,rest)) s /\
            ht_ready pc stack layout classes aux keep a bs st s)
       (\t. ht_drive_resume (word_add a (word(2 + LENGTH xs))) rest pc stack (FST layout) (read RAX t) t /\
            keep t /\ (read RAX t = word 0 \/
              ?st'. ht_advance (CONS (val c) (MAP val xs)) st = SOME st' /\
                ht_ready pc stack layout classes aux keep
                  (word_add a (word(2 + LENGTH xs))) rest st' t))`;;

let HT_ROUTE_LAYOUT =
  let layout = mk_var("layout",type_of ht_layout_tm) in
  let rec fields tm =
    if fst(dest_type(type_of tm)) = "prod" then
      mk_icomb(`FST:A#B->A`,tm) :: fields(mk_icomb(`SND:A#B->B`,tm)) else [tm] in
  let earlier = [`prior:num->type->bool`;`old:num->term->bool`;`k:num`] in
  GENL (earlier @ [layout]) (REWRITE_RULE[PAIR] (SPECL (earlier @ fields layout) HT_ROUTE_KNOWN));;

let HT_DECL_HANDLER = prove
 (ht_decl_handler_spec,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "place") (LABEL_TAC "aux")) THEN
  REWRITE_TAC[FORALL_PAIR_THM;hoare] THEN
  MAP_EVERY X_GEN_TAC [`us:type list`;`vs:term list`;`db:(term list#term)list`;
                       `ns:(num list)list`;`pending:ht_rule option`;
                       `bs:byte list`;`a:int64`;`c:byte`;`xs:byte list`;`rest:byte list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "op") (LABEL_TAC "take")) THEN
  X_GEN_TAC `s:x86state` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "route") (LABEL_TAC "ready")) THEN
  USE_THEN "ready" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_ready]) THEN
  FIRST_ASSUM (fun th -> USE_THEN "take" (fun tk ->
    STRIP_ASSUME_TAC(MATCH_MP HT_CURSOR_RECORD (CONJ th tk)))) THEN
  USE_THEN "place" (fun p -> FIRST_ASSUM (fun c -> FIRST_ASSUM(fun h ->
    ASSUME_TAC(MATCH_MP HT_PLACE_ROUTE (CONJ p (CONJ c h)))))) THEN
  USE_THEN "route" (STRIP_ASSUME_TAC o REWRITE_RULE[ht_drive_route;ht_drive_call;FST;SND]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o CONV_RULE(REWR_CONV(SPEC_ALL ht_static))) THEN
  USE_THEN "aux" (MP_TAC o SPECL
     [`(us:type list,vs:term list,db:(term list#term)list,ns:(num list)list,pending:ht_rule option)`;
      `bs:byte list`;`c:byte`;`xs:byte list`;`rest:byte list`;`a:int64`;`s:x86state`] o
     REWRITE_RULE[ht_advances] o CONJUNCT1 o REWRITE_RULE[ht_aux_frame]) THEN
  ASM_REWRITE_TAC[FST;SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `prior:num->type->bool` (X_CHOOSE_THEN `old:num->term->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "advance")))) THEN
  MP_TAC(SPECL [`prior:num->type->bool`;`old:num->term->bool`;`val(c:byte)`;mk_var("layout",type_of ht_layout_tm);
     `us:type list`;`vs:term list`;`xs:byte list`;`word_add a (word 1):int64`;`classes:int64`;
     `pc + 229`;`word_sub stack (word 8):int64`;`word(pc+54):int64`] HT_ROUTE_LAYOUT) THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP HT_CONTINUE th)) THEN
  BETA_TAC THEN X_GEN_TAC `t:x86state` THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub s (word 8)) (word 8):int64 = s`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "rip")
     (CONJUNCTS_THEN2 (LABEL_TAC "rsp") (LABEL_TAC "status"))) (LABEL_TAC "frame")) THEN
  W(fun (asl,_) ->
    STRIP_ASSUME_TAC(MATCH_MP HT_DECL_INPUT (end_itlist CONJ
      (map (fun n -> assoc n asl)
        ["place";"aux";"ready";"take";"route";"frame";"rip";"rsp"])))) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "status" (DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th]) STRIP_ASSUME_TAC) THEN
  DISJ2_TAC THEN EXISTS_TAC `(us':type list,vs':term list,db:(term list#term)list,
                               ns:(num list)list,pending:ht_rule option)` THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_KNOWN_DECLS) THEN
  ASM_REWRITE_TAC[ht_ready] THEN
  USE_THEN "advance" MATCH_MP_TAC THEN ASM_REWRITE_TAC[FST;SND]);;
