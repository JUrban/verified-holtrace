(* The search, matcher and alpha call share scratch storage. A saved
   argument is never inside any of the three calls' writable areas. *)
needs "../../proof/bin_leaf_calls.ml";;

let ht_lf_writes = new_definition
 `ht_lf_writes (stack:int64) (ctx:int64) (work:int64) =
     [(word_sub stack (word 80),80);(ctx,1074069568);(work,2147483648)]`;;

let ht_lf_space = new_definition
 `ht_lf_space pc stack nodes nt base ctx work <=>
    ALLPAIRS nonoverlapping
      [(word pc:int64,LENGTH ht_bin_leaf_mc);(stack,8);(nodes,2147483648);(nt,536870912);
       (word_sub base (word 16),16);(base,2147483648)]
      (ht_lf_writes stack ctx work) /\
    nonoverlapping (ctx,1074069568) (work,2147483648) /\
    nonoverlapping (word_sub stack (word 80),80) (work,2147483648) /\
    nonoverlapping (word_sub stack (word 80),80) (ctx,1074069568)`;;

let ht_lf_saved_space = new_definition
 `ht_lf_saved_space stack (ws:(int64#num)list) <=>
    ALL (nonoverlapping (word_sub stack (word 40),40)) ws`;;

let ht_lf_sub = new_definition
 `ht_lf_sub stack ctx work ws <=>
    !r. ALL (nonoverlapping r) (ht_lf_writes stack ctx work) ==> ALL (nonoverlapping r) ws`;;

let ht_lf_areas = [ht_lf_space;ht_lf_writes;ht_lf_saved_space;
  ht_abs_scratch;ht_ex_space;ht_mt_space;ht_alpha_space;ALLPAIRS;ALL;
  fst HT_BIN_LEAF_EXEC;fst HT_BIN_EXCLUDE_EXEC;fst HT_BIN_MATCH_EXEC;fst HT_BIN_ALPHA_EXEC];;

let HT_LF_AREAS = prove
 (`!pc stack nodes nt base ctx work. ht_lf_space pc stack nodes nt base ctx work ==>
    nonoverlapping (word pc,LENGTH ht_bin_leaf_mc) (word_sub stack (word 48),48) /\
    nonoverlapping (word pc,LENGTH ht_bin_leaf_mc) (word_sub stack (word 48),8) /\
    nonoverlapping (word_sub base (word 16),16) (word_sub stack (word 48),48) /\
    ht_ex_space (pc+147) (word_sub stack (word 48)) nodes work /\
    ALL (nonoverlapping (base,2147483648)) (ht_abs_scratch (word_sub stack (word 48)) work) /\
    ht_mt_space (pc+370) (word_sub stack (word 48)) nodes nt ctx work /\
    ht_alpha_space (pc+749) (word_sub stack (word 48)) nodes nt work`,
  REWRITE_TAC ht_lf_areas THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_LF_KEEP = prove
 (`!pc stack nodes nt base ctx work. ht_lf_space pc stack nodes nt base ctx work ==>
    ht_lf_saved_space stack (ht_abs_scratch (word_sub stack (word 48)) work) /\
    ht_lf_saved_space stack [(word_sub stack (word 48),8)] /\
    ht_lf_saved_space stack [(ctx,1074069568);(work,1073741824)] /\
    ALL (nonoverlapping (ctx,1074069568)) [(word_sub stack (word 48),48)] /\
    ALL (nonoverlapping (ctx,1074069568)) [(word_sub stack (word 48),8)] /\
    ALL (nonoverlapping (ctx,1074069568)) (ht_abs_scratch (word_sub stack (word 48)) work) /\
    ALL (nonoverlapping (ctx,1074069568)) [(work,2147483648)] /\
    ALL (nonoverlapping (base,2147483648)) [(word_sub stack (word 48),48)]`,
  REWRITE_TAC ht_lf_areas THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_LF_SUB = prove
 (`!stack ctx work.
    ht_lf_sub stack ctx work [(word_sub stack (word 48),48)] /\
    ht_lf_sub stack ctx work [(word_sub stack (word 48),8)] /\
    ht_lf_sub stack ctx work (ht_abs_scratch (word_sub stack (word 48)) work) /\
    ht_lf_sub stack ctx work [(ctx,1074069568);(work,1073741824)] /\
    ht_lf_sub stack ctx work [(work,2147483648)]`,
  REWRITE_TAC[ht_lf_sub;ht_abs_scratch;ht_lf_writes;ALL;FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_LF_UNMARK_KEEP = prove
 (`!s t. (MAYCHANGE [RIP;RDX;RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> read RSP t = read RSP s /\ read RDI t = read RDI s /\ read RSI t = read RSI s /\
        read R8 t = read R8 s /\ read R9 t = read R9 s /\ ht_bin_preserve [] s t`,
  HT_BIN_PRESERVE_TAC);;

let HT_LF_EXCLUDE_KEEP = ht_bin_preserve_rule HT_LF_EXCLUDE
  `[(word_sub stack (word 48):int64,48)]`;;
let HT_LF_MATCH_KEEP = ht_bin_preserve_rule HT_LF_MATCH
  `[(word_sub stack (word 48):int64,8)]`;;
let HT_LF_RETRY_KEEP = ht_bin_preserve_rule HT_LF_RETRY
  `[(word_sub stack (word 48):int64,8)]`;;
let HT_LF_RETURN_KEEP = ht_bin_preserve_rule HT_LF_RETURN `[]:(int64#num)list`;;
let HT_LF_FLAG_KEEP = ht_bin_preserve_rule HT_LF_ZERO `[]:(int64#num)list`;;
