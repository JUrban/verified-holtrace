(* Install the compact type dictionary, ind operator and decoding table
   pointer. No incoming value is required at any of the destinations. *)
needs "../../proof/startup_data.ml";;
needs "../../proof/ainsert_code.ml";;

let ht_startup_mc = define_assert_from_elf "ht_startup_mc" "../startup.o"
 [0x48;0x8b;0x4a;0x20;0x4c;0x8b;0x42;0x38;0x4c;0x8b;0x8a;0xc8;0x01;0x00;0x00;0x48;
  0x8d;0x05;0xe7;0xfd;0xff;0xff;0x48;0x89;0x82;0x90;0x00;0x00;0x00;0x48;0x8d;0x80;
  0x00;0x02;0x00;0x00;0x49;0x89;0x01;0x49;0xc7;0x41;0x08;0x03;0x00;0x00;0x00;0x49;
  0xc7;0x41;0x10;0x00;0x00;0x00;0x00;0x48;0xc7;0x01;0x00;0x00;0x00;0x00;0x48;0xc7;
  0x41;0x08;0x00;0x00;0x00;0x00;0x48;0xc7;0xc0;0x01;0x00;0x00;0x00;0x49;0x89;0x41;
  0x18;0x48;0x89;0x82;0xd0;0x01;0x00;0x00;0x48;0x89;0x41;0x10;0xb8;0x02;0x00;0x00;
  0x00;0x48;0x89;0x82;0xd8;0x01;0x00;0x00;0x48;0x89;0x41;0x18;0x48;0x89;0x42;0x28;
  0x48;0xb8;0x04;0x00;0x00;0x00;0x03;0x00;0x00;0x00;0x49;0x89;0x00];;

let HT_STARTUP_EXEC = X86_MK_EXEC_RULE ht_startup_mc;;

let ht_start_changes = new_definition
 `ht_start_changes ctx tybase tbl op =
    MAYCHANGE [RIP;RAX;RCX;R8;R9] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_add ctx (word 144));
               memory :> bytes64 op;
               memory :> bytes64 (word_add op (word 8));
               memory :> bytes64 (word_add op (word 16));
               memory :> bytes64 tybase;
               memory :> bytes64 (word_add tybase (word 8));
               memory :> bytes64 (word_add op (word 24));
               memory :> bytes64 (word_add ctx (word 464));
               memory :> bytes64 (word_add tybase (word 16));
               memory :> bytes64 (word_add ctx (word 472));
               memory :> bytes64 (word_add tybase (word 24));
               memory :> bytes64 (word_add ctx (word 40));
               memory :> bytes64 tbl]`;;

let ht_start_writes = new_definition
 `ht_start_writes ctx tybase tbl op =
    [(tybase:int64,32);(tbl:int64,8);(op:int64,32);
     (word_add ctx (word 40):int64,8);(word_add ctx (word 144),8);
     (word_add ctx (word 464),16)]`;;

let ht_start_site = new_definition
 `ht_start_site pc ctx tybase tbl op <=>
    PAIRWISE nonoverlapping [(word pc,125);(ctx,512);(tybase,32);(tbl,8);(op,32)]`;;

let ht_start_pointers = new_definition
 `ht_start_pointers ctx tybase tbl op s <=>
    read RDX s = ctx /\
    read (memory :> bytes64 (word_add ctx (word 32))) s = tybase /\
    read (memory :> bytes64 (word_add ctx (word 56))) s = tbl /\
    read (memory :> bytes64 (word_add ctx (word 456))) s = op`;;

let ht_started = new_definition
 `ht_started classes ctx tybase tbl op s <=>
    read (memory :> bytes64 (word_add ctx (word 144))) s = classes /\
    read (memory :> bytes64 op) s = word_add classes (word 512) /\
    read (memory :> bytes64 (word_add op (word 8))) s = word 3 /\
    read (memory :> bytes64 (word_add op (word 16))) s = word 0 /\
    read (memory :> bytes64 tybase) s = word 0 /\
    read (memory :> bytes64 (word_add tybase (word 8))) s = word 0 /\
    read (memory :> bytes64 (word_add op (word 24))) s = word 1 /\
    read (memory :> bytes64 (word_add ctx (word 464))) s = word 1 /\
    read (memory :> bytes64 (word_add tybase (word 16))) s = word 1 /\
    read (memory :> bytes64 (word_add ctx (word 472))) s = word 2 /\
    read (memory :> bytes64 (word_add tybase (word 24))) s = word 2 /\
    read (memory :> bytes64 (word_add ctx (word 40))) s = word 2 /\
    read (memory :> bytes64 tbl) s = word 12884901892`;;

let ht_startup_spec =
 `!pc ctx tybase tbl op.
    ht_start_site pc ctx tybase tbl op
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_startup_mc /\
           read RIP s = word pc /\ ht_start_pointers ctx tybase tbl op s)
      (\s. read RIP s = word(pc+125) /\
           ht_started (word_sub (word pc) (word 515)) ctx tybase tbl op s)
      (ht_start_changes ctx tybase tbl op)`;;

let HT_STARTUP = prove
 (ht_startup_spec,
  REWRITE_TAC[ht_start_site;PAIRWISE;ALL;ht_start_pointers;ht_started;ht_start_changes] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC HT_STARTUP_EXEC (1--21) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_ADD;WORD_VAL;GSYM (WORD_REDUCE_CONV `word_neg(word 537):int64`)] THEN
  CONV_TAC WORD_RULE);;

let ht_start_frame = new_definition
 `ht_start_frame ctx tybase tbl op s t <=>
    read RSP t = read RSP s /\ read RBX t = read RBX s /\
    read R12 t = read R12 s /\ read R13 t = read R13 s /\
    read RDI t = read RDI s /\ read RSI t = read RSI s /\ read RDX t = read RDX s /\
    ht_protected (ht_start_writes ctx tybase tbl op) s t`;;

let HT_START_FRAME = prove
 (`!ctx tybase tbl op s t.
    ht_start_changes ctx tybase tbl op s t ==> ht_start_frame ctx tybase tbl op s t`,
  REWRITE_TAC[ht_start_changes;ht_start_frame;ht_start_writes] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THENL
   [HT_READ_FRAME_TAC;HT_READ_FRAME_TAC;HT_READ_FRAME_TAC;HT_READ_FRAME_TAC;
    HT_READ_FRAME_TAC;HT_READ_FRAME_TAC;HT_READ_FRAME_TAC;HT_PROTECT_TAC]);;
