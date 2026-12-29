(* A sufficient loader contract for either entry point. Every state
   read in this contract is a read of the initial state. The streaming
   parameters describe the actual files, addresses and proposed hints.
   Nothing is assumed about the result of either prologue. *)
needs "../../proof/goals_frame.ml";;

let ht_flat_space = new_definition
 `ht_flat_space pc ip r l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors <=>
    let k = LENGTH vectors in
    let m = LENGTH (bs:byte list) in
    let b = ht_flat_end (word f) k in
    let w = ht_flat_writes (word f) k m in
    ht_flat_vm ((pc+173)+183) r l d t f n (6+k) /\
    ht_deck_space pc (word f) cfg vr k /\
    LENGTH(APPEND bs extra) < 2 EXP 64 /\
    rq_static l d r (val a) (LENGTH(APPEND bs extra)) /\
    rq_static l d r (val b) m /\
    ALL (ht_flat_vector l d r) (ht_scale_items ptr ws axs vectors) /\
    nonoverlapping (b,m) (word f,112+16*k) /\
    ALLPAIRS nonoverlapping
      [(word(pc+173),183);(word((pc+173)+183),940);(word t,8*9775);
       (word(r+16),8);(word f,16);(g,LENGTH(gs:byte list));(a,LENGTH(APPEND bs extra))] w /\
    ht_flat_hold ip r a (APPEND bs extra) ctx cfg ptr ws root pins axs vr vectors w /\
    ht_arena_external ((ip+920)+579) (word(r+24)) a (APPEND bs extra)
      ctx ptr ws root pins axs vr vectors`;;

let ht_flat_stream = new_definition
 `ht_flat_stream pc ip r ra l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors s <=>
    ht_flat_space pc ip r l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors /\
    bytes_loaded s (word pc) ht_deck_mc /\
    bytes_loaded s (word(pc+173)) ht_sheet_mc /\
    bytes_loaded s (word((pc+173)+183)) rq_runtime_mc /\
    read RIP s = word pc /\ ht_flat_args r l d t f n s /\
    read RBX s = a /\ read R14 s = word(LENGTH bs) /\
    read R12 s = word(LENGTH(APPEND bs extra)) /\ read R13 s = ctx /\ read RBP s = cfg /\
    ht_flat_fd l d r s (word f) g gs /\ rq_get (read memory s) (r+16) = word ip /\
    ht_mapped_initial ip r l d s a (APPEND bs extra) ctx cfg ra ptr ws root pins axs vr vectors`;;

let HT_FLAT_FIXED = prove
 (`!pc ip r ra l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors s u.
    ht_flat_stream pc ip r ra l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors s /\
    ht_protected (ht_flat_writes (word f) (LENGTH vectors) (LENGTH bs)) s u
    ==> bytes_loaded u (word((pc+173)+183)) rq_runtime_mc /\
        ht_flat_fd l d r u (word f) g gs /\
        rq_get (read memory u) (r+16) = word ip /\
        ht_mapped_initial ip r l d u a (APPEND bs extra) ctx cfg ra ptr ws root pins axs vr vectors`,
  REWRITE_TAC[ht_flat_stream;ht_flat_space;LET_DEF;LET_END_DEF;ALLPAIRS;
    rq_get;GSYM READ_COMPONENT_COMPOSE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME THEN MAP_EVERY EXISTS_TAC
      [`ht_flat_writes (word f) (LENGTH(vectors:(int64#int16 list)list)) (LENGTH(bs:byte list))`;`s:x86state`];
    MATCH_MP_TAC HT_FLAT_FIRST THEN MAP_EVERY EXISTS_TAC
      [`s:x86state`;`ht_flat_writes (word f) (LENGTH(vectors:(int64#int16 list)list)) (LENGTH(bs:byte list))`];
    MATCH_MP_TAC HT_WORD_FRAME THEN MAP_EVERY EXISTS_TAC
      [`ht_flat_writes (word f) (LENGTH(vectors:(int64#int16 list)list)) (LENGTH(bs:byte list))`;`s:x86state`];
    MATCH_MP_TAC HT_FLAT_MAPPED THEN MAP_EVERY EXISTS_TAC
      [`s:x86state`;`ht_flat_writes (word f) (LENGTH(vectors:(int64#int16 list)list)) (LENGTH(bs:byte list))`]] THEN
  ASM_REWRITE_TAC[fst RQ_RUNTIME_EXEC]);;

let HT_FLAT_READER = prove
 (`!pc ip r ra l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors s u buf.
    ht_flat_stream pc ip r ra l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors s /\
    ht_protected (ht_flat_writes (word f) (LENGTH vectors) (LENGTH bs)) s u /\
    ht_flat_args r l d t f n u /\ read RIP u = word((pc+173)+183) /\
    ht_flat_head (word f) a bs extra ptr ws axs vectors u /\
    LENGTH buf <= LENGTH bs /\
    ht_input u (ht_flat_end (word f) (LENGTH vectors)) buf /\
    read (memory :> bytes64 (word_add (word f) (word 40))) u = word(LENGTH buf)
    ==> rq_native_entry ((pc+173)+183) r l d t f n gs
          (CONS (ht_echo_edge bs extra) (CONS buf (ht_scale_files (read memory u) ptr ws axs vectors))) u /\
        rq_get (read memory u) (r+16) = word ip /\
        ht_mapped_initial ip r l d u a (APPEND bs extra) ctx cfg ra ptr ws root pins axs vr vectors /\
        ht_arena_external ((ip+920)+579) (word(r+24)) a (APPEND bs extra)
          ctx ptr ws root pins axs vr vectors`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun call -> FIRST_ASSUM (fun frame ->
    STRIP_ASSUME_TAC(MATCH_MP HT_FLAT_FIXED (CONJ call frame)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_flat_stream;ht_flat_space;LET_DEF;LET_END_DEF] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_flat_stream`)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_FLAT_NATIVE THEN
  SUBGOAL_THEN `LENGTH(CONS (ht_echo_edge bs extra)
       (CONS buf (ht_scale_files (read memory u) ptr ws axs vectors))) = 6+LENGTH vectors`
    (fun h -> ASM_REWRITE_TAC[h]) THENL
   [REWRITE_TAC[ht_scale_files;ht_scale_items;LENGTH_MAP;LENGTH] THEN ARITH_TAC;
    CONJ_TAC THENL
     [FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_flat_head;ht_deck_head] o
       check (fun th -> fst(strip_comb(concl th)) = `ht_flat_head`)) THEN SIMP_TAC[];
      MATCH_MP_TAC HT_FLAT_DIRECTORY THEN MAP_EVERY EXISTS_TAC [`g:int64`;`a:int64`] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_mapped_initial;LET_DEF;LET_END_DEF;ht_reserve_empty] o
        check (fun th -> fst(strip_comb(concl th)) = `ht_mapped_initial` &&
                          vfree_in `u:x86state` (concl th))) THEN SIMP_TAC[]]]);;

let HT_FLAT_AFTER_BUILD = prove
 (`!pc ip r ra l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors s u.
    ht_flat_stream pc ip r ra l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors s /\
    (MAYCHANGE [RIP;R10;R11;RAX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(word_add (word f) (word 16),96 + 16 * LENGTH vectors)]) s u /\
    ht_deck_post pc (word f) a (word(LENGTH bs)) (word(LENGTH(APPEND bs extra)))
      (ht_flat_word (ptr,ws)) (ht_flat_word (axs 0)) (ht_flat_word (axs 1))
      (ht_flat_word (axs 2)) (MAP ht_flat_word vectors) u
    ==> ht_protected [(word_add (word f) (word 16),96+16*LENGTH vectors)] s u /\
        read RIP u = word(pc+173) /\ ht_flat_args r l d t f n u /\
        read RBX u = a /\ read R14 u = word(LENGTH bs) /\
        read R12 u = word(LENGTH(APPEND bs extra)) /\ read R13 u = ctx /\ read RBP u = cfg /\
        ht_flat_head (word f) a bs extra ptr ws axs vectors u /\
        bytes_loaded u (word(pc+173)) ht_sheet_mc /\ ht_input u a bs`,
  REWRITE_TAC[ht_flat_stream;ht_flat_args;ht_flat_space;LET_DEF;LET_END_DEF;
    ht_deck_post;ht_flat_head;LENGTH_MAP;ALLPAIRS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_FLAT_BUILD) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_flat_writes;ALL]) THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME THEN MAP_EVERY EXISTS_TAC
      [`[(word_add (word f) (word 16):int64,96+16*LENGTH(vectors:(int64#int16 list)list))]`;
       `s:x86state`] THEN ASM_REWRITE_TAC[fst HT_SHEET_EXEC;ALL];
    SUBGOAL_THEN `ht_input u a (APPEND bs extra)` MP_TAC THENL
     [MATCH_MP_TAC HT_PROTECTED_INPUT THEN MAP_EVERY EXISTS_TAC
       [`[(word_add (word f) (word 16):int64,96+16*LENGTH(vectors:(int64#int16 list)list))]`;
        `s:x86state`] THEN ASM_REWRITE_TAC[ALL] THEN
      FIRST_ASSUM(MP_TAC o REWRITE_RULE[ht_mapped_initial;LET_DEF;LET_END_DEF;ht_reserve_empty] o
        check (fun th -> fst(strip_comb(concl th)) = `ht_mapped_initial`)) THEN SIMP_TAC[];
      SIMP_TAC[HT_INPUT_APPEND]]]);;

let HT_FLAT_VIEW = prove
 (`!pc ip r ra l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors s v buf.
    ht_flat_stream pc ip r ra l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors s /\
    ht_echo_image (rq_decode_row (word t) (read memory s)) /\
    ht_protected (ht_flat_writes (word f) (LENGTH vectors) (LENGTH bs)) s v /\
    ht_flat_args r l d t f n v /\ read RIP v = word((pc+173)+183) /\
    ht_flat_head (word f) a bs extra ptr ws axs vectors v /\
    read RBX v = a /\ read R12 v = word(LENGTH(APPEND bs extra)) /\
    read R13 v = ctx /\ read RBP v = cfg /\
    LENGTH buf <= LENGTH bs /\
    ht_input v (ht_flat_end (word f) (LENGTH vectors)) buf /\
    read (memory :> bytes64 (word_add (word f) (word 40))) v = word(LENGTH buf)
    ==> ht_mapped_view ((pc+173)+183) ip r ra gs bs buf v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`v:x86state`,`u:x86state`] (SPEC_ALL HT_FLAT_READER)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ht_mapped_view] THEN
  MAP_EVERY EXISTS_TAC
    [`extra:byte list`;`l:num`;`d:num`;`t:num`;`f:num`;`n:num`;`a:int64`;`ctx:int64`;`cfg:int64`;
     `ptr:int64`;`ws:int16 list`;`root:int64`;`pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`;
     `axs:num->int64#int16 list`;`vr:int64`;`vectors:(int64#int16 list)list`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_ROW_KEEP THEN MAP_EVERY EXISTS_TAC
   [`9775`;`ht_flat_writes (word f) (LENGTH(vectors:(int64#int16 list)list)) (LENGTH(bs:byte list))`;
    `s:x86state`] THEN ASM_REWRITE_TAC[HT_SHEET_ROWS;LE_REFL] THEN
  FIRST_ASSUM (MP_TAC o REWRITE_RULE[ht_flat_stream;ht_flat_space;LET_DEF;LET_END_DEF;ALLPAIRS] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_flat_stream`)) THEN SIMP_TAC[]);;

let HT_FLAT_GAP = prove
 (`!b a f c m n k.
    nonoverlapping (b:int64,m) (f,112+16*k) /\
    nonoverlapping (a,m+n) (b,m) /\ nonoverlapping (c,183) (b,m) /\
    nonoverlapping (c,183) (word_add f (word 40),8)
    ==> nonoverlapping (b,m) (a,m) /\ nonoverlapping (b,m) (c,183) /\
        nonoverlapping (b,m) (word_add f (word 32),8) /\
        nonoverlapping (b,m) (word_add f (word 40),8) /\
        nonoverlapping (word_add f (word 40),8) (c,183)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_MAP_SUB THEN EXISTS_TAC `a:int64,m+n:num` THEN
    CONJ_TAC THENL [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
     MATCH_MP_TAC HT_MAP_OFFSET THEN EXISTS_TAC `0` THEN REWRITE_TAC[WORD_ADD_0] THEN ARITH_TAC];
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_MAP_SUB THEN EXISTS_TAC `f:int64,112+16*k` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_MAP_OFFSET THEN EXISTS_TAC `32` THEN REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC HT_MAP_SUB THEN EXISTS_TAC `f:int64,112+16*k` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_MAP_OFFSET THEN EXISTS_TAC `40` THEN REWRITE_TAC[] THEN ARITH_TAC;
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]]);;

let HT_FLAT_DECK = prove
 (`!pc ip r ra l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors s.
    ht_flat_stream pc ip r ra l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors s /\
    ht_echo_image (rq_decode_row (word t) (read memory s))
    ==> ht_deck_entry pc ip r ra gs bs s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_flat_stream;ht_flat_args;ht_flat_space;
    LET_DEF;LET_END_DEF;ht_mapped_initial;ALLPAIRS;ht_flat_writes;ALL] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_flat_stream`)) THEN
  REWRITE_TAC[ht_deck_entry] THEN
  MAP_EVERY EXISTS_TAC [`a:int64`;`word(LENGTH(APPEND (bs:byte list) extra)):int64`;
    `word f:int64`;`cfg:int64`;`ht_flat_word (ptr,ws)`;
    `ht_flat_word ((axs:num->int64#int16 list) 0)`;`ht_flat_word ((axs:num->int64#int16 list) 1)`;
    `ht_flat_word ((axs:num->int64#int16 list) 2)`;`vr:int64`;
    `MAP ht_flat_word vectors`] THEN
  SUBGOAL_THEN `ht_td_vectors vr vectors s` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[ht_reserve_empty] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_reserve_empty`)) THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_FLAT_SOURCE) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_MAP]) THEN
  ASM_SIMP_TAC[LENGTH_MAP;HT_FLAT_ROWS] THEN
  X_GEN_TAC `u:x86state` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HT_FLAT_AFTER_BUILD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `112+16*LENGTH(vectors:(int64#int16 list)list) < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[ht_deck_space] o
      check (fun th -> fst(strip_comb(concl th)) = `ht_deck_space`)) THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ht_sheet_entry] THEN
  MAP_EVERY EXISTS_TAC [`a:int64`;`ht_flat_end (word f) (LENGTH(vectors:(int64#int16 list)list))`;
                        `word f:int64`] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_flat_head;ht_deck_head;GSYM ht_flat_end] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_flat_head`)) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_flat_args] o
    check (fun th -> fst(strip_comb(concl th)) = `ht_flat_args`)) THEN
  MP_TAC(SPECL [`ht_flat_end (word f) (LENGTH(vectors:(int64#int16 list)list))`;
    `a:int64`;`word f:int64`;`word(pc+173):int64`;`LENGTH(bs:byte list)`;
    `LENGTH(extra:byte list)`;`LENGTH(vectors:(int64#int16 list)list)`] HT_FLAT_GAP) THEN
  ANTS_TAC THENL [RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND]) THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_APPEND]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:x86state`;`buf:byte list`] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_FLAT_SCAN) THEN
  MP_TAC(SPEC_ALL HT_FLAT_VIEW) THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ht_flat_args] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_FLAT_PROTECT THEN EXISTS_TAC `u:x86state` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] HT_FLAT_HEAD) THEN
    MAP_EVERY EXISTS_TAC [`u:x86state`;`LENGTH(bs:byte list)`] THEN ASM_REWRITE_TAC[]]);;

let ht_goals_flat = new_definition
 `ht_goals_flat stream pc r ra gs files s <=>
    if stream then
      ?ip l d t f n g a bs extra ctx cfg ptr ws root pins axs vr vectors.
        files = [bs] /\
        ht_flat_stream pc ip r ra l d t f n g gs a bs extra ctx cfg ptr ws root pins axs vr vectors s /\
        ht_echo_image (rq_decode_row (word t) (read memory s))
    else
      ?l d t f n. ht_request_call pc r l d t f n gs files s /\
                  rq_get (read memory s) (r+16) = ra`;;

let HT_GOALS_FLAT_ENTRY = prove
 (`!stream pc r ra gs files s.
    ht_goals_flat stream pc r ra gs files s
    ==> ht_goals_entry stream pc r ra gs files s`,
  GEN_TAC THEN BOOL_CASES_TAC `stream:bool` THEN REWRITE_TAC[ht_goals_flat;ht_goals_entry] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`ip:num`;`bs:byte list`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_FLAT_DECK THEN
  MAP_EVERY EXISTS_TAC [`l:num`;`d:num`;`t:num`;`f:num`;`n:num`;`g:int64`;`a:int64`;
    `extra:byte list`;`ctx:int64`;`cfg:int64`;`ptr:int64`;`ws:int16 list`;`root:int64`;
    `pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`;
    `axs:num->int64#int16 list`;`vr:int64`;`vectors:(int64#int16 list)list`] THEN
  ASM_REWRITE_TAC[]);;

let HT_GOALS_FLAT_MACHINE = prove
 (`!stream pc r ra gs files.
    hoare x86 (ht_goals_flat stream pc r ra gs files)
              (ht_goals_return stream r ra gs)`,
  REWRITE_TAC[hoare] THEN
  MESON_TAC[HT_GOALS_FLAT_ENTRY;REWRITE_RULE[hoare] HT_GOALS_CHECKER]);;
