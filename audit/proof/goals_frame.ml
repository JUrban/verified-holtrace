(* Writes by the two short prologues. Group the descriptors written
   by the builder and the two stores made by the declaration scanner. *)
needs "../../proof/goals_directory.ml";;

let HT_FLAT_BUILD = prove
 (`!s u f n.
    (MAYCHANGE [RIP;R10;R11;RAX;RSI] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(word_add f (word 16),96 + 16 * n)]) s u
    ==> ht_protected [(word_add f (word 16),96 + 16*n)] s u /\
    read RBX u = read RBX s /\
    read R12 u = read R12 s /\
    read R13 u = read R13 s /\
    read RBP u = read RBP s /\
    read RSP u = read RSP s /\
    read RDI u = read RDI s /\
    read RDX u = read RDX s /\
    read RCX u = read RCX s /\
    read R8 u = read R8 s /\
    read R9 u = read R9 s /\
    read R14 u = read R14 s`,
  HT_PROTECT_TAC);;

let HT_FLAT_SCAN = prove
 (`!s u f b m.
    (MAYCHANGE [RIP;R10;R11;R14;RAX] ,, MAYCHANGE [ZMM0;ZMM1;ZMM2;ZMM3;ZMM4;ZMM5] ,,
     MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(b,m)] ,,
     MAYCHANGE [memory :> bytes64 (word_add f (word 40))]) s u
    ==> ht_protected [(b,m);(word_add f (word 40),8)] s u /\
    read RBX u = read RBX s /\
    read R12 u = read R12 s /\
    read R13 u = read R13 s /\
    read RBP u = read RBP s /\
    read RSP u = read RSP s /\
    read RDI u = read RDI s /\
    read RDX u = read RDX s /\
    read RCX u = read RCX s /\
    read R8 u = read R8 s /\
    read R9 u = read R9 s /\
    read RSI u = read RSI s`,
  HT_PROTECT_TAC);;

let ht_flat_writes = new_definition
 `ht_flat_writes f n m = [(word_add f (word 16),96+16*n);
    (ht_flat_end f n,m);(word_add f (word 40),8)]`;;

let HT_FLAT_PROTECT = prove
 (`!s u v f n m.
    ht_protected [(word_add f (word 16),96+16*n)] s u /\
    ht_protected [(ht_flat_end f n,m);(word_add f (word 40),8)] u v
    ==> ht_protected (ht_flat_writes f n m) s v`,
  REWRITE_TAC[ht_flat_writes;ht_protected;ALL] THEN MESON_TAC[]);;

let HT_FLAT_HEAD = prove
 (`!s u f m a bs extra ptr ws axs vectors.
    let n = LENGTH vectors in
    let b = ht_flat_end f n in
    let w = [(b,m);(word_add f (word 40),8)] in
    ht_flat_head f a bs extra ptr ws axs vectors s /\
    read RSI u = read RSI s /\ ht_protected w s u /\
    112+16*n < 2 EXP 64 /\ nonoverlapping (b,m) (f,112+16*n)
    ==> ht_flat_head f a bs extra ptr ws axs vectors u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `n=LENGTH(vectors:(int64#int16 list)list)` THEN
  ABBREV_TAC `b=ht_flat_end f n` THEN
  REWRITE_TAC[ht_flat_head;ht_deck_head;ht_deck_pair] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;
    ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC] THEN
  FIRST [MATCH_MP_TAC HT_WORD_FRAME;MATCH_MP_TAC HT_PROTECTED_INPUT] THEN
  MAP_EVERY EXISTS_TAC [`[(b:int64,m:num);(word_add f (word 40),8)]`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ALL;HT_DECK_LENGTH;LENGTH_MAP] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_flat_hold = new_definition
 `ht_flat_hold ip r a bs ctx cfg ptr ws root pins axs vr vectors w <=>
    ALLPAIRS nonoverlapping [(word ip,LENGTH ht_reserve_mc);
      (word(ip+920),LENGTH ht_scale_relay_mc);(cfg,96)] w /\
    ht_arena_clear ((ip+920)+579) (word(r+24)) a bs ctx ptr ws root pins axs vr vectors w`;;

let HT_FLAT_MAPPED = prove
 (`!ip r l d s a bs ctx cfg ra ptr ws root pins axs vr vectors w u.
    ht_mapped_initial ip r l d s a bs ctx cfg ra ptr ws root pins axs vr vectors /\
    ht_protected w s u /\ ht_flat_hold ip r a bs ctx cfg ptr ws root pins axs vr vectors w
    ==> ht_mapped_initial ip r l d u a bs ctx cfg ra ptr ws root pins axs vr vectors`,
  REWRITE_TAC[ht_mapped_initial;LET_DEF;LET_END_DEF;ht_flat_hold;ALLPAIRS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_CODE_FRAME;MATCH_MP_TAC HT_ARENA_ARGS;
    MATCH_MP_TAC HT_ARENA_EMPTY THEN EXISTS_TAC `s:x86state`] THEN
  EXISTS_TAC `w:(int64#num)list` THEN TRY (EXISTS_TAC `s:x86state`) THEN ASM_REWRITE_TAC[]);;

let HT_FLAT_FIRST = prove
 (`!l d r s p a gs u w.
    ht_flat_fd l d r s p a gs /\ ht_protected w s u /\
    ALL (nonoverlapping (p,16)) w /\ ALL (nonoverlapping (a,LENGTH gs)) w
    ==> ht_flat_fd l d r u p a gs`,
  REWRITE_TAC[ht_flat_fd] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
    let th = MATCH_MP HT_PROTECTED_WORDS (CONJ h k) in
    if not (vfree_in `p:int64` (concl th)) then failwith "pointer" else
    let eq = REWRITE_RULE[ht_same_words] th in
    ASSUME_TAC eq THEN ASSUME_TAC(REWRITE_RULE[WORD_ADD_0;ARITH] (SPEC `0` eq)))) THEN
  ASM_SIMP_TAC[ARITH] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
  MAP_EVERY EXISTS_TAC [`w:(int64#num)list`;`s:x86state`] THEN ASM_REWRITE_TAC[]);;
