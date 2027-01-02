(* The free-leaf service may destroy every volatile register. All
   caller state needed to resume the traversal is saved explicitly. *)
needs "../../proof/bin_general_induct.ml";;

let ht_gg_saved = new_definition
 `ht_gg_saved stack nodes nt base used mask (s:x86state) <=>
     read (memory :> bytes64 (word_sub stack (word 8))) s = nodes /\
     read (memory :> bytes64 (word_sub stack (word 16))) s = nt /\
     read (memory :> bytes64 (word_sub stack (word 24))) s = base /\
     read (memory :> bytes64 (word_sub stack (word 32))) s = used /\
     read (memory :> bytes64 (word_sub stack (word 40))) s = mask`;;

let ht_gg_stack_rules =
  map (fun k -> WORD_RULE (vsubst
     [mk_small_numeral (8*k),`n:num`;mk_small_numeral (8*k-8),`m:num`]
     `word_add (word_sub (s:int64) (word n)) (word 8) = word_sub s (word m)`))
    (1--4) @ (WORD_RULE `word_sub (s:int64) (word 0) = s`::ht_lf_rules);;

let ht_gg_step k = ht_gg_steps [k] THEN RULE_ASSUM_TAC (REWRITE_RULE ht_gg_stack_rules);;

let HT_GG_CALL = prove
 (`!pc stack nodes nt base i j used mask.
    nonoverlapping (word pc,LENGTH ht_bin_general_mc) (word_sub stack (word 48),48)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_general_mc /\ read RIP s = word(pc+308) /\
          read RSP s = stack /\ C_ARGUMENTS [nodes;nt;i;j;base;used] s /\ read R10 s = mask)
     (\s. read RIP s = word(pc+336) /\ read RSP s = word_sub stack (word 48) /\
          C_ARGUMENTS [nodes;nt;i;j;base;used] s /\
          read (memory :> bytes64 (word_sub stack (word 48))) s = word(pc+321) /\
          ht_gg_saved stack nodes nt base used mask s)
     (MAYCHANGE [RIP;RSP] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                 memory :> bytes64 (word_sub stack (word 16));
                 memory :> bytes64 (word_sub stack (word 24));
                 memory :> bytes64 (word_sub stack (word 32));
                 memory :> bytes64 (word_sub stack (word 40));
                 memory :> bytes64 (word_sub stack (word 48))])`,
  REWRITE_TAC[ht_gg_saved;C_ARGUMENTS] THEN ht_gg_start THEN
  EVERY(map ht_gg_step (1--6)) THEN ht_lf_finish);;

let HT_GG_BACK = prove
 (`!pc stack nodes nt base used mask r.
    ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_general_mc /\ read RIP s = word(pc+321) /\
          read RSP s = word_sub stack (word 40) /\ read RAX s = r /\
          ht_gg_saved stack nodes nt base used mask s)
     (\s. read RIP s = word(pc+(if r = word 0 then 252 else 268)) /\
          read RSP s = stack /\ read RDI s = nodes /\ read RSI s = nt /\
          read R8 s = base /\ read R9 s = used /\ read R10 s = mask)
     (MAYCHANGE [RIP;RSP;RDI;RSI;R8;R9;R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REWRITE_TAC[ht_gg_saved] THEN ht_gg_start THEN EVERY(map ht_gg_step (1--5)) THEN
  ht_gg_steps [6;7] THEN ht_seek_split `(r:int64) = word 0` THENL
   [ALL_TAC;ht_gg_steps [8]] THEN ht_lf_finish);;

let HT_GG_CALL_KEEP = ht_bin_preserve_rule HT_GG_CALL `[(word_sub stack (word 48):int64,48)]`;;
let HT_GG_BACK_KEEP = ht_bin_preserve_rule HT_GG_BACK `[]:(int64#num)list`;;
