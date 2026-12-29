(* Addresses relative to the body loop's RSP. The 224 bytes below it
   cover the CALL and the deepest declaration handler. The 32 bytes
   starting at RSP hold three saved registers and the return address. *)
needs "../outer-proof/route.ml";;

let ht_scratch = new_definition
 `ht_scratch layout stack =
    CONS (word_sub stack (word 224),224) (ht_regions layout)`;;

let ht_place = new_definition
 `ht_place layout pc stack classes <=>
    ht_space layout /\
    ALL (nonoverlapping (word_sub stack (word 224),256)) (ht_regions layout) /\
    ALLPAIRS nonoverlapping
      [(word pc,LENGTH ht_drive_mc);(word(pc+229),LENGTH ht_dispatch_mc);(classes,512)]
      (ht_scratch layout stack)`;;

let ht_cursor = new_definition
 `ht_cursor layout stack a bs <=>
    LENGTH (bs:byte list) < 2 EXP 64 /\
    ALL (nonoverlapping (a,LENGTH bs)) (ht_scratch layout stack)`;;

let HT_CURSOR_SUB = prove
 (`!areas:(int64#num)list. !a n k m.
    ALL (nonoverlapping (a,n)) areas /\ k + m <= n
    ==> ALL (nonoverlapping (word_add a (word k),m)) areas`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRUCT_CASES_TAC (ISPEC `h:int64#num` (cases "prod")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [NONOVERLAPPING_TAC; ASM_MESON_TAC[]]);;

let HT_CURSOR_PREFIX = prove
 (`!layout stack a bs prefix rest.
    ht_cursor layout stack a bs /\ bs = APPEND prefix rest
    ==> ht_cursor layout stack (word_add a (word(LENGTH prefix))) rest`,
  REWRITE_TAC[ht_cursor] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `LENGTH(bs:byte list) < 2 EXP 64` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;
    MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `LENGTH(bs:byte list)` THEN
    ASM_SIMP_TAC[LENGTH_APPEND;LE_REFL] THEN ASM_MESON_TAC[LENGTH_APPEND]]);;

let HT_CURSOR_RECORD = prove
 (`!layout stack a bs c xs rest.
    ht_cursor layout stack a bs /\ ht_take_record bs = SOME(c,xs,rest)
    ==> ht_cursor layout stack (word_add a (word(2 + LENGTH xs))) rest /\
        ht_cursor layout stack (word_add a (word 1)) xs /\ LENGTH xs < 2 EXP 64 - 1`,
  REWRITE_TAC[ht_cursor;HT_TAKE_RECORD;HT_TAKE_LINE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(bs:byte list) = 2 + LENGTH(xs:byte list) + LENGTH(rest:byte list)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ARITH_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `LENGTH(bs:byte list)` THEN
  (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_ARITH_TAC]));;

let HT_AREAS_LIMIT = prove
 (`!areas:(int64#num)list. !a n m.
    ALL (nonoverlapping (a,n)) areas /\ m <= n
    ==> ALL (nonoverlapping (a,m)) areas`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`areas:(int64#num)list`;`a:int64`;`n:num`;`0`;`m:num`]
    HT_CURSOR_SUB) THEN REWRITE_TAC[ADD_CLAUSES;WORD_ADD_0]);;

let HT_PLACE_ROUTE = prove
 (`!layout pc stack classes a bs.
    ht_place layout pc stack classes /\ ht_cursor layout stack a bs /\
    LENGTH bs < 2 EXP 64 - 1
    ==> ht_wrapper_space layout ht_dispatch_mc (pc+229) (word_sub stack (word 8)) a bs classes`,
  REWRITE_TAC[ht_place;ht_cursor;ht_scratch;ht_wrapper_space;ALLPAIRS;ALL;
    WORD_RULE `word_sub (word_sub s (word 8)) (word 216):int64 = word_sub s (word 224)`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY (NONOVERLAPPING_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC HT_AREAS_LIMIT THEN EXISTS_TAC `256` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let HT_WRAPPER_PROTECTED = prove
 (`!layout stack s t.
    ht_wrapper_frame layout (word_sub stack (word 8)) s t ==>
    ht_protected (ht_scratch layout stack) s t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_wrapper_frame;ht_scratch;ht_regions;ht_writable;
              ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_WRAPPER_TABLE = prove
 (`!layout stack s t pc classes.
    ht_place layout pc stack classes /\
    ht_wrapper_frame layout (word_sub stack (word 8)) s t ==>
    read (memory :> bytes64 (word_add (FST layout) (word 144))) t =
    read (memory :> bytes64 (word_add (FST layout) (word 144))) s`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_place;ht_space;ht_regions;PAIRWISE;ht_wrapper_frame;
              ht_writable;ht_protected;ALL;FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun (_,w) ->
    let addr = rand(rand(lhand(lhand w))) in
    FIRST_X_ASSUM (fun th -> MP_TAC (SPECL [addr;`8`] th))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
                  REWRITE_TAC[bytes64;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]]);;

let HT_PROTECTED_BYTE = prove
 (`!writes s t a n i.
    ht_protected writes s t /\ ALL (nonoverlapping (a,n)) writes /\ i+1 <= n ==>
    read (memory :> bytes8 (word_add a (word i))) t =
    read (memory :> bytes8 (word_add a (word i))) s`,
  REWRITE_TAC[ht_protected] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`word_add a (word i):int64`;`1`]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HT_CURSOR_SUB THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[bytes8;READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]]);;

let ht_static = new_definition
 `ht_static pc classes s <=>
    bytes_loaded s (word pc) ht_drive_mc /\
    bytes_loaded s (word(pc+229)) ht_dispatch_mc /\
    ht_digits classes s /\ ht_shorts classes s`;;

let HT_KEEP_STATIC = prove
 (`!pc classes writes s t.
    ht_static pc classes s /\ ht_protected writes s t /\
    ALLPAIRS nonoverlapping
      [(word pc,LENGTH ht_drive_mc);(word(pc+229),LENGTH ht_dispatch_mc);(classes,512)]
      writes
    ==> ht_static pc classes t`,
  REWRITE_TAC[ht_static;ALLPAIRS;bytes_loaded;GSYM ht_input;HT_DIGITS_BOUND;HT_SHORTS_BOUND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HT_PROTECTED_INPUT];ASM_MESON_TAC[HT_PROTECTED_INPUT];ALL_TAC;ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN
  W(fun (_,w) ->
    let i = rand(rand(rand(rand(lhand(lhand w))))) in
    MP_TAC(SPECL [`writes:(int64#num)list`;`s:x86state`;`t:x86state`;`classes:int64`;`512`;i]
      HT_PROTECTED_BYTE)) THEN
  ASM_SIMP_TAC[] THEN (ANTS_TAC THENL [ASM_ARITH_TAC;SIMP_TAC[]]));;
