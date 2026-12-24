(* Commit one operator and two constants. Both tables grow towards
   smaller addresses. The initial ind row counts only in the first. *)
needs "../../proof/atypes.ml";;

let ht_ainsert_mc = define_assert_from_elf "ht_ainsert_mc" "../ainsert.o"
  [0x4c;0x8b;0x83;0xd0;0x01;0x00;0x00;0x4c;0x3b;0x83;0xe8;0x01;
   0x00;0x00;0x72;0x03;0x31;0xc0;0xc3;0x48;0x8b;0x93;0xc8;0x01;
   0x00;0x00;0x48;0x83;0xea;0x20;0x4d;0x8b;0x4d;0x00;0x4d;0x8b;
   0x55;0x08;0x4c;0x89;0x0a;0x4c;0x89;0x52;0x08;0x4c;0x89;0x62;
   0x10;0x4c;0x89;0x5a;0x18;0x48;0x8b;0x8b;0xe0;0x01;0x00;0x00;
   0x48;0x83;0xe9;0x40;0x4d;0x8b;0x4d;0x10;0x4d;0x8b;0x55;0x18;
   0x4c;0x89;0x09;0x4c;0x89;0x51;0x08;0x48;0x89;0x69;0x10;0x4c;
   0x89;0x79;0x18;0x4d;0x8b;0x4d;0x20;0x4d;0x8b;0x55;0x28;0x4c;
   0x89;0x49;0x20;0x4c;0x89;0x51;0x28;0x4c;0x89;0x71;0x30;0x48;
   0x89;0x41;0x38;0x48;0x89;0x93;0xc8;0x01;0x00;0x00;0x49;0xff;
   0xc0;0x4c;0x89;0x83;0xd0;0x01;0x00;0x00;0x48;0x89;0x8b;0xe0;
   0x01;0x00;0x00;0x48;0x83;0x83;0x78;0x01;0x00;0x00;0x60;0x48;
   0x83;0xab;0x80;0x01;0x00;0x00;0x02;0x48;0xc7;0x83;0x88;0x01;
   0x00;0x00;0x02;0x00;0x00;0x00;0xb8;0x01;0x00;0x00;0x00;0xc3];;

let HT_AINSERT_EXEC = X86_MK_EXEC_RULE ht_ainsert_mc;;

let ht_aw_changes = new_definition
 `ht_aw_changes ctx p q =
    MAYCHANGE [RIP;RSP;RAX;RDX;RCX;R8;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 p;
               memory :> bytes64 (word_add p (word 8));
               memory :> bytes64 (word_add p (word 16));
               memory :> bytes64 (word_add p (word 24));
               memory :> bytes64 q;
               memory :> bytes64 (word_add q (word 8));
               memory :> bytes64 (word_add q (word 16));
               memory :> bytes64 (word_add q (word 24));
               memory :> bytes64 (word_add q (word 32));
               memory :> bytes64 (word_add q (word 40));
               memory :> bytes64 (word_add q (word 48));
               memory :> bytes64 (word_add q (word 56));
               memory :> bytes64 (word_add ctx (word 456));
               memory :> bytes64 (word_add ctx (word 464));
               memory :> bytes64 (word_add ctx (word 480));
               memory :> bytes64 (word_add ctx (word 376));
               memory :> bytes64 (word_add ctx (word 384));
               memory :> bytes64 (word_add ctx (word 392))]`;;

let ht_aw_writes = new_definition
 `ht_aw_writes ctx p q =
    [(p:int64,32);(q:int64,64);(word_add ctx (word 456):int64,16);
     (word_add ctx (word 480),8);(word_add ctx (word 376),24)]`;;

let ht_aw_frame = new_definition
 `ht_aw_frame ctx p q s t <=>
    read RBX t = read RBX s /\ ht_protected (ht_aw_writes ctx p q) s t`;;

let HT_AW_FRAME = prove
 (`!ctx p q s t. ht_aw_changes ctx p q s t ==> ht_aw_frame ctx p q s t`,
  REWRITE_TAC[ht_aw_changes;ht_aw_frame;ht_aw_writes] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  CONJ_TAC THENL [HT_READ_FRAME_TAC;HT_PROTECT_TAC]);;

let ht_aw_site = new_definition
 `ht_aw_site pc stack ctx p q buf <=>
    PAIRWISE nonoverlapping [(ctx,496);(p,32);(q,64)] /\
    ALLPAIRS nonoverlapping [(word pc,168);(stack,8);(buf,48)] [(ctx,496);(p,32);(q,64)]`;;

let ht_aw_regs = new_definition
 `ht_aw_regs pc stack ra ctx buf arity slot st abstr absfn repfn s <=>
    bytes_loaded s (word pc) ht_ainsert_mc /\ read RIP s = word pc /\ read RSP s = stack /\
    read (memory :> bytes64 stack) s = ra /\ read RBX s = ctx /\ read R13 s = buf /\
    read R12 s = arity /\ read RBP s = slot /\ read R11 s = st /\ read R14 s = abstr /\
    read R15 s = absfn /\ read RAX s = repfn`;;

let ht_aw_fields = new_definition
 `ht_aw_fields buf a b c d e f s <=>
    read (memory :> bytes64 buf) s = a /\
    read (memory :> bytes64 (word_add buf (word 8))) s = b /\
    read (memory :> bytes64 (word_add buf (word 16))) s = c /\
    read (memory :> bytes64 (word_add buf (word 24))) s = d /\
    read (memory :> bytes64 (word_add buf (word 32))) s = e /\
    read (memory :> bytes64 (word_add buf (word 40))) s = f`;;

let ht_aw_cursors = new_definition
 `ht_aw_cursors ctx p q pin n limit left s <=>
    read (memory :> bytes64 (word_add ctx (word 456))) s = p /\
    read (memory :> bytes64 (word_add ctx (word 464))) s = word n /\
    read (memory :> bytes64 (word_add ctx (word 480))) s = q /\
    read (memory :> bytes64 (word_add ctx (word 488))) s = word limit /\
    read (memory :> bytes64 (word_add ctx (word 376))) s = pin /\
    read (memory :> bytes64 (word_add ctx (word 384))) s = word left`;;

let ht_aw_rows = new_definition
 `ht_aw_rows p q a b c d e f arity slot st abstr absfn repfn s <=>
    read (memory :> bytes64 p) s = a /\
    read (memory :> bytes64 (word_add p (word 8))) s = b /\
    read (memory :> bytes64 (word_add p (word 16))) s = arity /\
    read (memory :> bytes64 (word_add p (word 24))) s = st /\
    read (memory :> bytes64 q) s = c /\
    read (memory :> bytes64 (word_add q (word 8))) s = d /\
    read (memory :> bytes64 (word_add q (word 16))) s = slot /\
    read (memory :> bytes64 (word_add q (word 24))) s = absfn /\
    read (memory :> bytes64 (word_add q (word 32))) s = e /\
    read (memory :> bytes64 (word_add q (word 40))) s = f /\
    read (memory :> bytes64 (word_add q (word 48))) s = abstr /\
    read (memory :> bytes64 (word_add q (word 56))) s = repfn`;;

let HT_AW_LIMIT = prove
 (`!pc stack ra ctx n limit. limit <= n /\ n < 2 EXP 64 ==>
    ensures x86
     (\s. bytes_loaded s (word pc) ht_ainsert_mc /\ read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\ read RBX s = ctx /\
          read (memory :> bytes64 (word_add ctx (word 464))) s = word n /\
          read (memory :> bytes64 (word_add ctx (word 488))) s = word limit)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 0)
     (MAYCHANGE [RIP;RSP;RAX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(word n:int64) < val(word limit:int64))` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;NOT_LT;ARITH_RULE `limit <= n /\ n < m ==> limit < m`];ALL_TAC] THEN
  X86_SIM_TAC HT_AINSERT_EXEC (1--5));;

let ht_aw_write_spec =
 `!pc stack ra ctx buf arity slot st abstr absfn repfn p q pin n limit left a b c d e f.
    n < limit /\ limit < 2 EXP 64 /\ ht_aw_site pc stack ctx p q buf ==>
    ensures x86
     (\s. ht_aw_regs pc stack ra ctx buf arity slot st abstr absfn repfn s /\
          ht_aw_fields buf a b c d e f s /\
          ht_aw_cursors ctx (word_add p (word 32)) (word_add q (word 64)) pin n limit (2+left) s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\ read RAX s = word 1 /\
          ht_aw_cursors ctx p q (word_add pin (word 96)) (SUC n) limit left s /\
          read (memory :> bytes64 (word_add ctx (word 392))) s = word 2 /\
          ht_aw_rows p q a b c d e f arity slot st abstr absfn repfn s)
     (ht_aw_changes ctx p q)`;;

let HT_AW_WRITE = prove
 (ht_aw_write_spec,
  REWRITE_TAC[ht_aw_site;PAIRWISE;ALLPAIRS;ALL;ht_aw_regs;ht_aw_fields;ht_aw_cursors;
              ht_aw_rows;ht_aw_changes;SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word n:int64) < val(word limit:int64)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n < limit /\ limit < m ==> n < m`];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC HT_AINSERT_EXEC (1--5) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE `word_sub (word_add p x) x:int64 = p`]) THEN
  X86_STEPS_TAC HT_AINSERT_EXEC (6--13) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[WORD_RULE `word_sub (word_add p x) x:int64 = p`]) THEN
  X86_STEPS_TAC HT_AINSERT_EXEC (14--34) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1;WORD_ADD;
    WORD_RULE `word_sub (word_add x y) x:int64 = y`]);;
