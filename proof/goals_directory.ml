(* Convert an array of little-endian pointer/length pairs to the
   indexed byte-buffer condition of the interpreter. All input lengths
   below are in bytes, except at the engine's halfword interface. *)
needs "../../proof/goals_table.ml";;

let ht_flat_fd = new_definition
 `ht_flat_fd l d r s p a bs <=>
    read (memory :> bytes64 p) s = a /\
    read (memory :> bytes64 (word_add p (word 8))) s = word(LENGTH bs) /\
    rq_static l d r (val a) (LENGTH bs) /\ LENGTH bs < 2 EXP 64 /\
    ht_input s a bs`;;

let ht_flat_fds = new_recursive_definition list_RECURSION
 `(ht_flat_fds l d r s p [] <=> T) /\
  (ht_flat_fds l d r s p (CONS bs files) <=>
    (?a. ht_flat_fd l d r s p a bs) /\
    ht_flat_fds l d r s (word_add p (word 16)) files)`;;

let HT_FLAT_BUFFER = prove
 (`!s a bs. ht_input s a bs ==> rq_buffer (read memory s) a bs`,
  REWRITE_TAC[rq_buffer;GSYM READ_COMPONENT_COMPOSE] THEN MESON_TAC[HT_START_BYTE]);;

let HT_FLAT_INDEX = prove
 (`!files l d r s f. ht_flat_fds l d r s (word f) files ==>
    !i. i < LENGTH files ==>
       let bs = EL i files in
       let a = rq_get (read memory s) (f+16*i) in
       val(rq_get (read memory s) ((f+16*i)+8)) = LENGTH bs /\
       rq_static l d r (val a) (LENGTH bs) /\ rq_buffer (read memory s) a bs`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_flat_fds;LENGTH;ARITH_RULE `~(i < 0)`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_flat_fd] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[EL;HD;MULT_CLAUSES;ADD_CLAUSES;rq_get;WORD_ADD;WORD_ADD_0;
       GSYM READ_COMPONENT_COMPOSE] THEN ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT;HT_FLAT_BUFFER];
    REWRITE_TAC[EL;TL;LT_SUC;ARITH_RULE `f+16*SUC i = (f+16)+16*i`] THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`l:num`;`d:num`;`r:num`;`s:x86state`;`f+16`]) THEN
    ASM_REWRITE_TAC[WORD_ADD] THEN SIMP_TAC[]]);;

let ht_flat_vm = new_definition
 `ht_flat_vm pc r l d t f n count <=>
    n < 2 EXP 64 /\ EVEN l /\ l <= d /\ d <= 2 EXP 63 /\
    r+24 < 2 EXP 64 /\ rq_outside l d r 24 /\
    rq_static l d r pc 940 /\ rq_static l d r t (8*9775) /\
    rq_static l d r f (16*(count+1))`;;

let ht_flat_args = new_definition
 `ht_flat_args r l d t f n s <=>
    read RSP s = word(r+16) /\ read RDI s = word f /\
    read RDX s = word l /\ read RCX s = word d /\
    read R8 s = word t /\ read R9 s = word n`;;

let HT_FLAT_NATIVE = prove
 (`!pc r l d t f n gs files s.
      ht_flat_vm pc r l d t f n (LENGTH files) /\
      ht_flat_args r l d t f n s /\ read RSI s = word(LENGTH files) /\
      bytes_loaded s (word pc) rq_runtime_mc /\ read RIP s = word pc /\
      ht_flat_fds l d r s (word f) (CONS gs files)
    ==> rq_native_entry pc r l d t f n gs files s`,
  REWRITE_TAC[ht_flat_vm;ht_flat_args;rq_native_entry;rq_layout] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (MP_TAC o MATCH_MP HT_FLAT_INDEX) THEN
  REWRITE_TAC[LENGTH;ARITH_RULE `i < SUC n <=> i <= n`]);;

let ht_flat_word = new_definition
 `ht_flat_word (v:int64#int16 list) = FST v,word(LENGTH(SND v)):int64`;;

let ht_flat_vector = new_definition
 `ht_flat_vector l d r (v:int64#int16 list) <=>
    2 * LENGTH(SND v) < 2 EXP 64 /\
    rq_static l d r (val(FST v)) (2 * LENGTH(SND v))`;;

let HT_FLAT_OCTETS = prove
 (`!ws p s. LENGTH(ht_scale_octets (read memory s) p ws) = 2*LENGTH ws /\
           ht_input s p (ht_scale_octets (read memory s) p ws)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_scale_octets;LENGTH;HT_INPUT_CONS;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM READ_COMPONENT_COMPOSE;ARITH] THENL
   [REWRITE_TAC[ht_input;GSYM bytes_loaded;bytes_loaded_nil];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let HT_FLAT_VECTORS = prove
 (`!vs l d r s p.
    ALL (ht_flat_vector l d r) vs /\
    ht_input s p (ht_deck_bytes (MAP ht_deck_double (MAP ht_flat_word vs)))
    ==> ht_flat_fds l d r s p
          (MAP (\v. ht_scale_octets (read memory s) (FST v) (SND v)) vs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;MAP;ht_flat_fds;HT_DECK_CONS] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_flat_vector;ht_flat_word;ht_deck_double;FST;SND] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC `FST(h:int64#int16 list)` THEN
    ASM_REWRITE_TAC[ht_flat_fd;HT_FLAT_OCTETS;ARITH_RULE `2*n=n+n`;WORD_ADD] THEN
    ASM_REWRITE_TAC[GSYM (ARITH_RULE `2*n=n+n`)];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ht_flat_vector]]);;

let HT_FLAT_EDGE = prove
 (`!bs extra s a f l d r.
    LENGTH(APPEND bs extra) < 2 EXP 64 /\
    rq_static l d r (val a) (LENGTH(APPEND bs extra)) /\
    ht_input s a (APPEND bs extra) /\
    ht_deck_pair f 16 (ht_deck_edge a (word(LENGTH bs)) (word(LENGTH(APPEND bs extra)))) s
    ==> ?p. ht_flat_fd l d r s (word_add f (word 16)) p (ht_echo_edge bs extra)`,
  GEN_TAC THEN ASM_CASES_TAC `bs:byte list = []` THENL
   [ASM_REWRITE_TAC[ht_echo_edge;ht_flat_fd;LENGTH;ht_deck_pair;ht_deck_edge;
       FST;SND;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ht_input;GSYM bytes_loaded;bytes_loaded_nil] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `a:int64` THEN
    ASM_REWRITE_TAC[ARITH] THEN RULE_ASSUM_TAC(REWRITE_RULE[rq_static;rq_outside]) THEN
    REWRITE_TAC[rq_static;rq_outside] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM (fun th -> ONCE_REWRITE_TAC[GSYM (MATCH_MP APPEND_BUTLAST_LAST th)]) THEN
  REWRITE_TAC[GSYM APPEND_ASSOC;APPEND] THEN
  REWRITE_TAC[ht_echo_edge;LAST_APPEND;LAST;APPEND_EQ_NIL;NOT_CONS_NIL;
    ht_flat_fd;ht_deck_pair;ht_deck_edge;FST;SND;
    GSYM APPEND_ASSOC;APPEND;LENGTH_APPEND;LENGTH;HT_INPUT_APPEND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `k=LENGTH(BUTLAST(bs:byte list))` THEN
  SUBGOAL_THEN `~(word(k+SUC 0):int64 = word 0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `k+SUC 0 < 2 EXP 64` MP_TAC THENL [ASM_ARITH_TAC;SIMP_TAC[WORD_EQ_0;DIMINDEX_64;ADD_CLAUSES;NOT_SUC]];
    ALL_TAC] THEN
  EXISTS_TAC `word_add a (word k):int64` THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;FST;SND; ARITH_RULE `SUC k = k+1`] THEN
  REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_RULE) THEN TRY ASM_ARITH_TAC THEN
  SUBGOAL_THEN `val(word_add a (word k):int64) = val a+k` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;DIMINDEX_64] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[rq_static;rq_outside]) THEN
    SUBGOAL_THEN `k < 2 EXP 64 /\ val(a:int64)+k < 2 EXP 64` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[MOD_LT]];
    MATCH_MP_TAC RQ_STATIC_PART THEN MAP_EVERY EXISTS_TAC
      [`val(a:int64)`;`k+SUC(LENGTH(extra:byte list))`] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let ht_flat_end = new_definition
 `ht_flat_end f n:int64 = word_add (word_add f (word 112)) (word(16*n))`;;

let ht_flat_head = new_definition
 `ht_flat_head f a bs extra ptr ws axs vectors s <=>
    ht_deck_head f a (word(LENGTH(bs:byte list))) (word(LENGTH(APPEND bs extra)))
      (ht_flat_word (ptr,ws)) (ht_flat_word (axs 0)) (ht_flat_word (axs 1))
      (ht_flat_word (axs 2)) (LENGTH vectors) s /\
    ht_input s (word_add f (word 112))
      (ht_deck_bytes (MAP ht_deck_double (MAP ht_flat_word vectors)))`;;

let HT_FLAT_ARRAY = prove
 (`!f a bs extra ptr ws axs vectors s.
    ht_flat_head f a bs extra ptr ws axs vectors s ==>
    ht_input s (word_add f (word 48))
      (ht_deck_bytes (MAP ht_deck_double (MAP ht_flat_word (ht_scale_items ptr ws axs vectors))))`,
  REWRITE_TAC[ht_flat_head;ht_deck_head;ht_deck_pair;ht_scale_items;MAP;HT_DECK_CONS;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_FLAT_DIRECTORY = prove
 (`!gs g f a bs extra ptr ws axs vectors s buf l d r.
    ht_flat_fd l d r s f g gs /\
    LENGTH(APPEND bs extra) < 2 EXP 64 /\
    rq_static l d r (val a) (LENGTH(APPEND bs extra)) /\ ht_input s a (APPEND bs extra) /\
    ht_flat_head f a bs extra ptr ws axs vectors s /\
    ALL (ht_flat_vector l d r) (ht_scale_items ptr ws axs vectors) /\
    rq_static l d r (val(ht_flat_end f (LENGTH vectors))) (LENGTH bs) /\
    LENGTH buf <= LENGTH bs /\ ht_input s (ht_flat_end f (LENGTH vectors)) buf /\
    read (memory :> bytes64 (word_add f (word 40))) s = word(LENGTH buf)
    ==> ht_flat_fds l d r s f (CONS gs (CONS (ht_echo_edge bs extra)
           (CONS buf (ht_scale_files (read memory s) ptr ws axs vectors))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ht_flat_fds;ht_scale_files;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `g:int64` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_FLAT_EDGE THEN EXISTS_TAC `a:int64` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ht_flat_head;ht_deck_head];
    EXISTS_TAC `ht_flat_end f (LENGTH(vectors:(int64#int16 list)list))` THEN
    ASM_REWRITE_TAC[ht_flat_fd;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[ht_flat_head;ht_deck_head;ht_flat_end];
      MATCH_MP_TAC RQ_STATIC_PART THEN MAP_EVERY EXISTS_TAC
       [`val(ht_flat_end f (LENGTH(vectors:(int64#int16 list)list)))`;`LENGTH(bs:byte list)`] THEN
      ASM_REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC;
      RULE_ASSUM_TAC (REWRITE_RULE[LENGTH_APPEND]) THEN ASM_ARITH_TAC];
    MATCH_MP_TAC HT_FLAT_VECTORS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_FLAT_ARRAY THEN MAP_EVERY EXISTS_TAC [`a:int64`;`bs:byte list`;`extra:byte list`] THEN
    ASM_REWRITE_TAC[]]);;

let HT_FLAT_SOURCE = prove
 (`!cfg ptr ws root (pins:A list) axs vr vectors s.
    ht_reserve_args cfg ptr ws root pins axs vr vectors s ==>
    ht_deck_source cfg (ht_flat_word (ptr,ws)) (ht_flat_word (axs 0)) (ht_flat_word (axs 1))
      (ht_flat_word (axs 2)) vr (LENGTH (MAP ht_flat_word vectors)) s`,
  REWRITE_TAC[ht_reserve_args;ht_deck_source;ht_flat_word;ht_deck_pair;
    FST;SND;LENGTH_MAP;WORD_ADD_0;ARITH] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_FLAT_ROWS = prove
 (`!vs p s. ht_td_vectors p vs s ==> ht_input s p (ht_deck_bytes (MAP ht_flat_word vs))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_td_vectors;ht_td_vector;ht_sg_goal;MAP;
    HT_DECK_CONS;ht_flat_word;FST;SND;CONJUNCT1 ht_deck_bytes] THENL
   [REWRITE_TAC[ht_input;GSYM bytes_loaded;bytes_loaded_nil];ALL_TAC] THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub p (word 352)) (word 352):int64 = p`;
              WORD_RULE `word_add (word_sub p (word 352)) (word 360):int64 = word_add p (word 8)`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
