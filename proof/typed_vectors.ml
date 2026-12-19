(* The anchor cursor walks the array of 16-byte descriptors forwards.
   It can only skip a prefix. All remaining words stay in the original
   read-only region, even after skipped or repeated declarations. *)
needs "../../proof/typed_dispatch.ml";;

let ht_td_vector = new_definition
 `ht_td_vector pin item s <=>
    ht_sg_goal (word_sub pin (word 352)) (FST item) (SND item) s`;;

let ht_td_vectors = new_recursive_definition list_RECURSION
 `(ht_td_vectors pin [] s <=> T) /\
  (ht_td_vectors pin (CONS item rest) s <=>
     ht_td_vector pin item s /\ ht_td_vectors (word_add pin (word 16)) rest s)`;;

let ht_td_vector_clear = new_recursive_definition list_RECURSION
 `(ht_td_vector_clear pin [] writes <=> T) /\
  (ht_td_vector_clear pin (CONS item rest) writes <=>
     ht_sg_clear (word_sub pin (word 352)) (FST item) (SND item) writes /\
     ht_td_vector_clear (word_add pin (word 16)) rest writes)`;;

let HT_TD_VECTOR = prove
 (`!pin ptr ws s. ht_td_vector pin (ptr,ws) s <=>
    read (memory :> bytes64 pin) s = ptr /\
    read (memory :> bytes64 (word_add pin (word 8))) s = word(LENGTH ws) /\ ht_ex_words ptr ws s`,
  REWRITE_TAC[ht_td_vector;ht_sg_goal;FST;SND;
    WORD_RULE `word_add (word_sub p (word 352)) (word 352):int64 = p`;
    WORD_RULE `word_add (word_sub p (word 352)) (word 360):int64 = word_add p (word 8)`]);;

let HT_TD_VECTORS_KEEP = prove
 (`!vs pin writes s t. ht_td_vector_clear pin vs writes /\ ht_protected writes s t /\
    ht_td_vectors pin vs s ==> ht_td_vectors pin vs t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_td_vector_clear;ht_td_vectors;ht_td_vector] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_SG_KEEP;FIRST_X_ASSUM MATCH_MP_TAC] THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;

let ht_td_window = new_definition
 `ht_td_window base vs pin rest <=>
    ?pre. vs:(int64#int16 list)list = APPEND pre rest /\
          pin:int64 = word_add base (word(16 * LENGTH pre))`;;

let HT_TD_WINDOW_START = prove
 (`!base vs. ht_td_window base vs base vs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_window] THEN EXISTS_TAC `[]:(int64#int16 list)list` THEN
  REWRITE_TAC[LENGTH;APPEND;MULT_CLAUSES;WORD_ADD_0]);;

let HT_TD_WINDOW_NEXT = prove
 (`!base vs pin item rest. ht_td_window base vs pin (CONS item rest) ==>
    ht_td_window base vs (word_add pin (word 16)) rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_window] THEN STRIP_TAC THEN
  EXISTS_TAC `APPEND pre [item:int64#int16 list]` THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;LENGTH_APPEND;LENGTH;GSYM WORD_ADD_ASSOC;
     GSYM WORD_ADD;ARITH_RULE `16 * (n + SUC 0) = 16 * n + 16`]);;

let HT_TD_WINDOW_READ = prove
 (`!base vs pin rest s. ht_td_window base vs pin rest /\ ht_td_vectors base vs s ==>
    ht_td_vectors pin rest s`,
  SUBGOAL_THEN `!pre base rest s. ht_td_vectors base (APPEND pre rest) s ==>
      ht_td_vectors (word_add base (word(16 * LENGTH pre))) rest s` ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;LENGTH;MULT_CLAUSES;WORD_ADD_0;ht_td_vectors] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`word_add base (word 16):int64`;`rest:(int64#int16 list)list`;`s:x86state`]) THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_SYM];
    REWRITE_TAC[ht_td_window] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]]);;

let ht_td_words = new_definition
 `ht_td_words vs = MAP (\item:int64#int16 list. MAP val (SND item)) vs`;;

let ht_td_required = new_definition
 `ht_td_required job ctx ds base vs s <=>
    ?pin rest. ht_td_window base vs pin rest /\ ht_an_cursor ctx pin (LENGTH rest) s /\
               ht_task_anchors job ds (ht_td_words rest) /\ LENGTH rest < 2 EXP 64`;;

let HT_TD_WORDS_LENGTH = prove
 (`!vs. LENGTH (ht_td_words vs) = LENGTH vs`,
  REWRITE_TAC[ht_td_words;LENGTH_MAP]);;

let HT_TD_REQUIRED_START = prove
 (`!ctx base vs s. ht_td_words vs = (ht_task_vectors job) /\ ht_an_cursor ctx base (LENGTH (ht_task_vectors job)) s ==>
    ht_td_required job ctx [] base vs s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_td_required] THEN
  MAP_EVERY EXISTS_TAC [`base:int64`;`vs:(int64#int16 list)list`] THEN
  MP_TAC(SPEC `vs:(int64#int16 list)list` HT_TD_WORDS_LENGTH) THEN
  ASM_REWRITE_TAC[HT_TD_WINDOW_START;HT_TASK_START;HT_TD_PLAN_LENGTH] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[HT_TD_PLAN_LENGTH]);;

let HT_TD_REQUIRED_EOF = prove
 (`!ctx ds base vs pc req s.
    ht_td_required job ctx ds base vs s /\ bytes_loaded s (word(pc+25720)) ht_anchor_mc /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    ht_tg_status ctx ds req s /\ 3+LENGTH(FILTER ht_subset_entry ds) <= 2 EXP 64
    ==> ?left. ht_td_eof_inputs job pc ctx ds req left s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_required;ht_an_cursor] THEN STRIP_TAC THEN
  EXISTS_TAC `ht_td_words rest` THEN ASM_REWRITE_TAC[ht_td_eof_inputs;HT_TD_WORDS_LENGTH]);;

let HT_TD_REQUIRED_MORE = prove
 (`!ctx ds base vs s d. ht_td_required job ctx ds base vs s ==>
    ht_td_required job ctx (CONS d ds) base vs s`,
  REWRITE_TAC[ht_td_required] THEN MESON_TAC[HT_TASK_MORE]);;

let HT_TD_REQUIRED_KEEP = prove
 (`!ctx ds base vs s t writes. ht_td_required job ctx ds base vs s /\
    ht_protected writes s t /\ ALL (nonoverlapping (word_add ctx (word 496),16)) writes ==>
    ht_td_required job ctx ds base vs t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_required;ht_an_cursor] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`pin:int64`;`rest:(int64#int16 list)list`] THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    let th = REWRITE_RULE[ht_same_words] (MATCH_MP HT_PROTECTED_WORDS (CONJ h k)) in
    MAP_EVERY (MP_TAC o C SPEC th) [`0`;`8`])) THEN
  ASM_SIMP_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ARITH]);;

let HT_TD_REQUIRED_STEP = prove
 (`!ctx ds base vs pin ptr ws rest s.
    ht_td_window base vs pin (CONS (ptr,ws) rest) /\
    SUC(LENGTH rest) < 2 EXP 64 /\
    (ht_an_cursor ctx pin (SUC(LENGTH(ht_td_words rest))) s /\
       ht_task_anchors job ds (CONS (MAP val ws) (ht_td_words rest)) \/
     ht_an_cursor ctx (word_add pin (word 16)) (LENGTH(ht_td_words rest)) s /\
       ht_task_anchors job ds (ht_td_words rest))
    ==> ht_td_required job ctx ds base vs s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_required;HT_TD_WORDS_LENGTH] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`pin:int64`;`CONS (ptr:int64,ws:int16 list) rest`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_td_words]) THEN ASM_REWRITE_TAC[ht_td_words;MAP;SND;LENGTH];
    MAP_EVERY EXISTS_TAC [`word_add pin (word 16):int64`;`rest:(int64#int16 list)list`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_TD_WINDOW_NEXT THEN EXISTS_TAC `ptr:int64,ws:int16 list` THEN ASM_REWRITE_TAC[];
      ASM_ARITH_TAC]]);;

let HT_TD_WATCH_READ = prove
 (`!pc stack ctx a c xs more ds base vs s.
    ht_td_landing pc stack ctx a c xs more T s /\
    ht_td_required job ctx ds base vs s /\ ht_td_vectors base vs s ==>
    ?pin ptr ws rest.
      ht_td_window base vs pin (CONS (ptr,ws) rest) /\
      ht_an_cursor ctx pin (SUC(LENGTH rest)) s /\ SUC(LENGTH rest) < 2 EXP 64 /\
      ht_task_anchors job ds (CONS (MAP val ws) (ht_td_words rest)) /\
      ht_td_vector pin (ptr,ws) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_td_landing;ht_an_watch;ht_td_required] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    ASSUME_TAC(MATCH_MP HT_TD_WINDOW_READ (CONJ h k)))) THEN
  MP_TAC(ISPEC `rest:(int64#int16 list)list` (cases "list")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN DISCH_THEN(DISJ_CASES_THEN
    (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[ht_an_cursor;LENGTH]) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_td_vectors;ht_td_words;MAP;SND;LENGTH]) THEN
  REWRITE_TAC[ht_td_words] THEN ASM_MESON_TAC[]);;

let ht_td_vector_finish_spec =
 `!pc oldpc entry stack ra ctx pin nb tb mb ptr ws names types nodes tms cells ends db used tm ds base vs rest.
    ht_td_window base vs pin (CONS (ptr,ws) rest) /\ SUC(LENGTH rest) < 2 EXP 64 /\
    SUC used < 2 EXP 64 /\ SUC(LENGTH db) < 2 EXP 64 /\
    ht_indexed ds /\ ht_task_anchors job ds (CONS (MAP val ws) (ht_td_words rest)) /\
    (?d. MEM d ds /\ tm = ht_anchor_fact d) ==>
    ensures x86
     (\s. ht_an_ready pc oldpc entry stack ra ctx pin (LENGTH rest) nb tb mb ptr ws names types nodes tms s /\
          read RIP s = word(pc+74) /\ read RSP s = stack /\ read RAX s = word 1 /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 176))) s = word(SUC(LENGTH db)) /\
          read (memory :> bytes64 (word_add ctx (word 184))) s = cells /\
          read (memory :> bytes64 (word_add ctx (word 200))) s = ends /\
          ht_archive cells ends (SUC used) tms (CONS ([],tm) db) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 1 /\
          ht_td_required job ctx ds base vs s)
     (ht_anchor_effect stack ctx)`;;

let HT_TD_VECTOR_FINISH = prove
 (ht_td_vector_finish_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC(INST [`ht_td_words rest`,`more:(num list)list`] (SPEC_ALL HT_ANCHOR_FINISH)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN EXISTS_TAC `d:ht_entry` THEN ASM_REWRITE_TAC[];
    DISCH_THEN HT_CHAIN_TAC] THENL
   [ASM_REWRITE_TAC[HT_TD_WORDS_LENGTH];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (fun h ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS h)) ASSUME_TAC) THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (SPEC_ALL HT_TD_REQUIRED_STEP |> INST [`t:x86state`,`s:x86state`]) THEN
  ASM_REWRITE_TAC[]);;
