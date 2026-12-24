(* Entry conditions entirely on the initial x86 state. No quantification
   over later states. Turn the VM's saved bytes and the builder's frame
   into one may-write list for the external buffers. *)
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "x86/proofs/base.ml";;
needs "../../proof/reserve_machine.ml";;

let HT_ARENA_OUTSIDE = prove
 (`!l d a n i. d <= 2 EXP 64 /\ nonoverlapping (a:int64,n) (word l,d-l) /\ i < n ==>
    rq_outside l d (val(word_add a (word i))) 1`,
  REWRITE_TAC[nonoverlapping;NONOVERLAPPING_MODULO_WORDWISE;DISJOINT;
              EXTENSION;IN_INTER;NOT_IN_EMPTY;IN_IMAGE;IN_ELIM_THM;rq_outside] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `x:int64 = word_add a (word i)` THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `val(x:int64) < l` THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `d <= val(x:int64)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `x:int64`) THEN MATCH_MP_TAC (TAUT `p ==> (~p ==> q)`) THEN
  CONJ_TAC THENL [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
     EXISTS_TAC `val(x:int64) - l` THEN REWRITE_TAC[GSYM WORD_ADD] THEN
     ASM_SIMP_TAC[ARITH_RULE `~(x < l) ==> l + (x-l) = x`;WORD_VAL] THEN ASM_ARITH_TAC]);;

let ht_arena_vm_writes = new_definition
 `ht_arena_vm_writes l d r = [(word l:int64,d-l);(word r,16)]`;;

let HT_ARENA_VM = prove
 (`!l d r s u. d <= 2 EXP 64 /\ r+24 < 2 EXP 64 /\ ht_scale_fixed r l d s u
    ==> ht_protected (ht_arena_vm_writes l d r) s u`,
  REWRITE_TAC[ht_arena_vm_writes;ht_protected;ALL;ht_scale_fixed;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[READ_BYTES_EQ] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`val(word_add a (word i):int64)`;`1`]) THEN
  REWRITE_TAC[rq_static;WORD_VAL;READ_BYTES_1;VAL_EQ] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC HT_ARENA_OUTSIDE THEN EXISTS_TAC `n:num` THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ALL]) THEN ASM_REWRITE_TAC[ARITH_RULE `(r+16)-r = 16`] THEN
  ASM_ARITH_TAC);;

let HT_ARENA_JOIN = prove
 (`!writes ctx s u v. ht_protected writes s u /\ ht_protected [(ctx,512)] u v ==>
    ht_protected (CONS (ctx,512) writes) s v`,
  REWRITE_TAC[ht_protected;ALL] THEN MESON_TAC[]);;

let HT_ARENA_OCTETS = prove
 (`!ws p s u. ht_ex_words p ws s /\ ht_ex_words p ws u ==>
    ht_scale_octets (read memory u) p ws = ht_scale_octets (read memory s) p ws`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_ex_words;ht_scale_octets;CONS_11] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC (SPECL [`read memory s`;`p:int64`] HT_SCALE_HALFWORD) THEN
  MP_TAC (SPECL [`read memory u`;`p:int64`] HT_SCALE_HALFWORD) THEN
  ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPEC `read (memory :> bytes8 p) s` VAL_BOUND) THEN
  MP_TAC(ISPEC `read (memory :> bytes8 p) u` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8;GSYM VAL_EQ;ARITH_RULE `2 EXP 8 = 256`] THEN
  MATCH_ACCEPT_TAC (prove
   (`!a b h x y. a < 256 ==> b < 256 ==> h = a + 256*x ==> h = b + 256*y ==> a=b /\ x=y`,
    REWRITE_TAC[ARITH_RULE `lo + 256 * hi = hi * 256 + lo`] THEN
    REPEAT GEN_TAC THEN MP_TAC(SPECL [`h:num`;`256`;`x:num`;`a:num`] DIVMOD_UNIQ) THEN
    MP_TAC(SPECL [`h:num`;`256`;`y:num`;`b:num`] DIVMOD_UNIQ) THEN MESON_TAC[])));;

let HT_ARENA_ROWS = prove
 (`!vs pin s u. ht_td_vectors pin vs s /\ ht_td_vectors pin vs u ==>
    MAP (\v. ht_scale_octets (read memory u) (FST v) (SND v)) vs =
    MAP (\v. ht_scale_octets (read memory s) (FST v) (SND v)) vs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_td_vectors;ht_td_vector;ht_sg_goal;MAP;CONS_11] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_ARENA_OCTETS THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM (MATCH_MP_TAC o SPEC `word_add pin (word 16):int64`) THEN ASM_REWRITE_TAC[]]);;

let HT_ARENA_FILES = prove
 (`!ptr ws axs vr vectors s u.
    ht_ex_words ptr ws s /\ ht_ex_words ptr ws u /\
    (!k. k < 3 ==> ht_ex_words (FST(axs k)) (SND(axs k)) s) /\
    (!k. k < 3 ==> ht_ex_words (FST(axs k)) (SND(axs k)) u) /\
    ht_td_vectors vr vectors s /\ ht_td_vectors vr vectors u
    ==> ht_scale_files (read memory u) ptr ws axs vectors =
        ht_scale_files (read memory s) ptr ws axs vectors`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ht_scale_files;ht_scale_items;MAP;FST;SND;CONS_11] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_ARENA_OCTETS;MATCH_MP_TAC HT_ARENA_OCTETS;
    MATCH_MP_TAC HT_ARENA_OCTETS;MATCH_MP_TAC HT_ARENA_OCTETS;
    MATCH_MP_TAC HT_ARENA_ROWS THEN EXISTS_TAC `vr:int64`] THEN ASM_SIMP_TAC[ARITH]);;

let HT_ARENA_ARGS = prove
 (`!writes s u cfg ptr ws root (pins:A list) axs vr vectors.
    ht_protected writes s u /\ ALL (nonoverlapping (cfg,96)) writes /\
    ht_reserve_args cfg ptr ws root pins axs vr vectors s
    ==> ht_reserve_args cfg ptr ws root pins axs vr vectors u`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    let th = REWRITE_RULE[ht_same_words] (MATCH_MP HT_PROTECTED_WORDS (CONJ h k)) in
    ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE[WORD_ADD_0;ARITH] (SPEC `0` th)))) THEN
  ASM_SIMP_TAC[ht_reserve_args;ARITH]);;

let ht_arena_clear = new_definition
 `ht_arena_clear pc stack a bs ctx ptr ws root pins axs vr vectors writes <=>
    ALLPAIRS nonoverlapping
      [(word_sub (word pc) (word 515),LENGTH ht_start_data);
       (word pc,LENGTH ht_startup_mc);(word(pc+125),LENGTH(ht_typed_program ht_ten_tail));
       (stack,8);(a,LENGTH(bs:byte list));(ptr,2*LENGTH(ws:int16 list));
       (ht_reserve_region ctx 2,8*2 EXP 28);
       (word_add (ht_reserve_region ctx 5) (word 8),8*(2 EXP 28-1));
       (ht_reserve_region ctx 16,8*2 EXP 28);
       (ht_reserve_region ctx 30,8);
       (ht_reserve_region ctx 43,8*2 EXP 28);
       (ht_reserve_region ctx 54,8*2 EXP 28);
       (ht_reserve_region ctx 57,8*SUC 0xffffff)] writes /\
    ht_pins_clear root pins writes /\
    (!k. k < 3 ==> ALL (nonoverlapping (FST(axs k),2 * LENGTH(SND(axs k):int16 list))) writes) /\
    ht_td_vector_clear vr vectors writes`;;

let HT_ARENA_EMPTY = prove
 (`!pc stack ra a bs ctx ptr ws root pins axs vr vectors s v writes.
    ht_protected writes s v /\
    ht_arena_clear pc stack a bs ctx ptr ws root pins axs vr vectors writes /\
    ht_reserve_empty pc stack ra a bs ctx ptr ws root pins axs vr vectors s
    ==> ht_reserve_empty pc stack ra a bs ctx ptr ws root pins axs vr vectors v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_reserve_empty;ht_arena_clear;ALLPAIRS] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT;
    MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_PROTECTED_INPUT;MATCH_MP_TAC HT_PINS_KEEP;MATCH_MP_TAC HT_SG_WORDS;
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_SG_WORDS;
    MATCH_MP_TAC HT_TD_VECTORS_KEEP;MATCH_MP_TAC HT_START_HEADS;
    MATCH_MP_TAC HT_START_TAIL;MATCH_MP_TAC HT_START_HEADS;MATCH_MP_TAC HT_WORD_FRAME;
    MATCH_MP_TAC HT_START_HEADS;MATCH_MP_TAC HT_START_HEADS;
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HT_WORD_FRAME] THEN
  MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_SIMP_TAC[GSYM (REWRITE_RULE[GSYM ht_input] bytes_loaded)] THEN
  REWRITE_TAC[ht_cell] THEN MATCH_MP_TAC HT_PROTECT_SUB THEN
  EXISTS_TAC `8*SUC 0xffffff` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let ht_arena_initial = new_definition
 `ht_arena_initial ip r l d s a bs ctx cfg ra ptr ws root pins axs vr vectors <=>
    let vm = ht_arena_vm_writes l d r in
    let both = CONS (ctx,512) vm in
    nonoverlapping (ctx,512) (word ip,920) /\
    nonoverlapping (ctx,512) (cfg,96) /\
    ALL (nonoverlapping (word ip,LENGTH ht_reserve_mc)) vm /\
    ALL (nonoverlapping (cfg,96)) vm /\
    ALL (nonoverlapping (word(ip+920),LENGTH ht_scale_relay_mc)) both /\
    ht_arena_clear ((ip+920)+579) (word(r+24)) a bs ctx ptr ws root pins axs vr vectors both /\
    bytes_loaded s (word ip) ht_reserve_mc /\
    bytes_loaded s (word(ip+920)) ht_scale_relay_mc /\
    ht_reserve_args cfg ptr ws root pins axs vr vectors s /\
    ht_reserve_empty ((ip+920)+579) (word(r+24)) ra a bs ctx ptr ws root pins axs vr vectors s`;;

let HT_ARENA_SITE = prove
 (`!ip r l d s a bs ctx cfg ra ptr ws root pins axs vr vectors.
    d <= 2 EXP 64 /\ r+24 < 2 EXP 64 /\
    ht_arena_initial ip r l d s a bs ctx cfg ra ptr ws root pins axs vr vectors ==>
    ht_reserve_site ip r l d s a bs ctx cfg ra ptr ws root pins axs vr vectors`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_arena_initial;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_reserve_site] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:x86state` THEN DISCH_TAC THEN
    CONJ_TAC THENL [MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_ARENA_ARGS] THEN
    MAP_EVERY EXISTS_TAC [`ht_arena_vm_writes l d r`;`s:x86state`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_ARENA_VM THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`u:x86state`;`v:x86state`] THEN STRIP_TAC THEN
    ABBREV_TAC `writes = CONS (ctx,512) (ht_arena_vm_writes l d r)` THEN
    SUBGOAL_THEN `ht_protected writes s v` ASSUME_TAC THENL
     [EXPAND_TAC "writes" THEN MATCH_MP_TAC HT_ARENA_JOIN THEN EXISTS_TAC `u:x86state` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_ARENA_VM THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    FIRST_ASSUM (fun kept ->
      let run = MATCH_MP (REWRITE_RULE[IMP_CONJ] HT_ARENA_EMPTY) kept in
      FIRST_ASSUM (fun clear -> let dest = MATCH_MP run clear in
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP dest))) THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC (REWRITE_RULE[ht_reserve_empty]) THEN
    REPEAT (FIRST_X_ASSUM (STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HT_CODE_FRAME THEN MAP_EVERY EXISTS_TAC [`writes:(int64#num)list`;`s:x86state`];
      MATCH_MP_TAC HT_ARENA_FILES THEN EXISTS_TAC `vr:int64`] THEN ASM_REWRITE_TAC[]]);;

let ht_arena_entry = new_definition
 `ht_arena_entry pc ip r ra gs bs s <=>
    ?extra l d t f n a ctx cfg ptr ws root pins axs vr vectors.
      rq_native_entry pc r l d t f n gs
        (CONS (ht_echo_edge bs extra) (CONS (ht_sheet val 2 bs) (ht_scale_files (read memory s) ptr ws axs vectors))) s /\
      ht_echo_image (rq_decode_row (word t) (read memory s)) /\
      read RBX s = a /\ read R12 s = word(LENGTH (APPEND (bs:byte list) extra)) /\
      read R13 s = ctx /\ read RBP s = cfg /\ rq_get (read memory s) (r+16) = word ip /\
      ht_arena_initial ip r l d s a (APPEND bs extra) ctx cfg ra ptr ws root pins axs vr vectors /\
      ht_reserve_space ((ip+920)+579) (word(r+24)) a (APPEND bs extra) ctx
        (ht_reserve_cap (word(LENGTH (APPEND bs extra)))) ptr ws root pins axs vr vectors`;;

let HT_ARENA_ENTRY = prove
 (`!pc ip r ra gs bs s.
    ht_arena_entry pc ip r ra gs bs s ==> ht_arena_call pc ip r ra gs bs s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_arena_entry;ht_arena_call] THEN STRIP_TAC THEN
  SUBGOAL_THEN `d <= 2 EXP 64 /\ r+24 < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [rq_native_entry]) THEN
    REWRITE_TAC[rq_layout] THEN STRIP_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_ASSUM (fun init -> ASSUME_TAC (MATCH_MP HT_ARENA_SITE
    (CONJ (ASSUME `d <= 2 EXP 64`) (CONJ (ASSUME `r+24 < 2 EXP 64`) init)))) THEN
  MAP_EVERY EXISTS_TAC
    [`extra:byte list`;`l:num`;`d:num`;`t:num`;`f:num`;`n:num`;`a:int64`;`ctx:int64`;`cfg:int64`;
     `ptr:int64`;`ws:int16 list`;`root:int64`;`pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`;
     `axs:num->int64#int16 list`;`vr:int64`;`vectors:(int64#int16 list)list`] THEN
  ASM_REWRITE_TAC[]);;

let HT_ARENA_ENTRY_MACHINE = prove
 (`!pc ip r ra gs bs.
    hoare x86 (ht_arena_entry pc ip r ra gs bs) (ht_echo_return r ra gs bs)`,
  REWRITE_TAC[hoare] THEN MESON_TAC[HT_ARENA_ENTRY;REWRITE_RULE[hoare] HT_ARENA_MACHINE]);;
