(* Composing the branches. At a request the caller must either stop
   with failure or establish a real comparison and resume the same
   traversal. Both choices have to lead to the postcondition. *)
needs "../../proof/bin_build_update.ml";;

let ht_bb_bad = new_definition
 `ht_bb_bad pc K goal <=>
    !t. K t /\ read RIP t = word(pc+673) ==> eventually x86 goal t`;;

let ht_bb_at = new_definition
 `ht_bb_at pc D (n:num) (p:num) (g:int32->ht_plain_tm) (b:ht_match_book) (path:(int32#int32)list) (i:int32) s <=>
    D n p g b path s /\ read R10 s = word(LENGTH path) /\ read RCX s = word_zx i /\
    (read RIP s = word(pc+17) \/
     read RIP s = word(pc+37) /\ read RAX s = word_shl (word_zx i) 4)`;;

let ht_bb_done = new_definition
 `ht_bb_done pc D (n:num) (p:num) (g:int32->ht_plain_tm) (b:ht_match_book) (path:(int32#int32)list) (j:int32) s <=>
    D n p g b path s /\ read R10 s = word(LENGTH path) /\
    read RIP s = word(pc+211) /\ read RAX s = word_zx j`;;

let ht_bb_answer = new_definition
 `ht_bb_answer pc D es bits mask n p g b path pat goal <=>
    !n' p' h c j t.
       ht_bb_done pc D n' p' h c path j t /\
       ht_bb_growth (ht_bin_live 1 n p) g (ht_bin_live 1 n' p') h /\ ht_mb_extends b c /\
       ht_bin_live 1 n' p' j /\ ht_bb_result es bits mask h c pat (h j)
       ==> eventually x86 goal t`;;

let ht_bb_ask = new_definition
 `ht_bb_ask pc D bits mask goal <=>
    !n p g b path i j s.
      D n p g b path s /\ read R10 s = word(LENGTH path) /\ read RIP s = word(pc+660) /\
      read RCX s = word_zx i /\ read RAX s = word_zx j /\
      ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
      (!c t. ht_bb_done pc D n p g c path j t /\
             ht_mb_extends b c /\ ht_mb_match bits mask g c (g i) (g j)
             ==> eventually x86 goal t)
      ==> eventually x86 goal s`;;

let ht_bb_walk = new_definition
 `ht_bb_walk pc D K es bits mask pat <=>
    !n p g b path i s goal.
      ht_bin_live 1 n p i /\ g i = pat /\ ht_bb_at pc D n p g b path i s /\
      ht_bb_bad pc K goal /\ ht_bb_ask pc D bits mask goal /\
      ht_bb_answer pc D es bits mask n p g b path pat goal
      ==> eventually x86 goal s`;;

let HT_BB_INFO = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path s. D n p g b path s ==>
      K s /\ bytes_loaded s (word pc) ht_bin_build_mc /\ read RDI s = nodes /\ read RSI s = nt /\
      read RDX s = ctx /\ read R8 s = ctl /\ read R9 s = work /\
      ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
      ht_bin_labels (ht_bin_live 1 n p) g var /\ ht_mb_valid es bits mask (ht_bin_live 1 n p) g b /\
      ht_mm_mem ctx st mask b s /\ ht_mt_path work path s /\ LENGTH path <= 134217728 /\
      ht_bb_counts ctl n p s /\ ht_bb_feed ctl refs hints s`,
  ht_bb_begin THEN ht_mt_reg `ht_bb_data` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_data]) THEN
  ht_mt_reg `ht_bb_context` (fun th ->
    FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP (el 1 (CONJUNCTS(REWRITE_RULE[ht_bb_context] th))))) THEN
  ASM_REWRITE_TAC[]);;

let ht_bb_env_arg th =
  ht_mt_reg `ht_bb_env` (fun e -> MATCH_MP_TAC(MATCH_MP th e));;

let ht_bb_use th args =
  ht_mt_reg `ht_bb_env` (fun e -> MATCH_MP_TAC(SPECL args (MATCH_MP th e))) THEN ht_mt_done_tac;;

let ht_bb_in n = mk_var(n,`:x86state`);;

let ht_bb_get name =
  ht_mt_reg `ht_bb_env` (fun e ->
    let rule = MATCH_MP HT_BB_INFO e in
    FIRST_ASSUM(fun th -> if rand(concl th) = ht_bb_in name
      then STRIP_ASSUME_TAC (MATCH_MP rule th) else failwith "state"));;

let ht_bb_spaces =
  ht_mt_reg `ht_bb_env` (fun e ->
    let ctx = CONJUNCT1(REWRITE_RULE[ht_bb_env] e) in
    let layout = CONJUNCT1(REWRITE_RULE[ht_bb_context] ctx) in
    ASSUME_TAC ctx THEN ASSUME_TAC layout THEN STRIP_ASSUME_TAC(MATCH_MP HT_BB_SPACE layout));;

let ht_bb_after th name =
  ht_mt_reg `ht_bb_env` (fun e ->
    let rule = REWRITE_RULE[IMP_CONJ] (MATCH_MP th e) in
    FIRST_ASSUM(fun a -> if rand(concl a) = ht_bb_in name then
      let have = MATCH_MP rule a in
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP have)
      else failwith "state"));;

let ht_bb_read = ht_bb_after HT_BB_HOLD_READ;;

let ht_bb_bad_tac =
  ht_mt_reg `ht_bb_bad` (MATCH_MP_TAC o REWRITE_RULE[ht_bb_bad]) THEN ht_mt_done_tac;;

let ht_bb_np = [`n:num`;`p:num`];;
let ht_bb_gb = [`g:int32->ht_plain_tm`;`b:ht_match_book`];;
let ht_bb_args = ht_bb_np @ ht_bb_gb @ [ht_mt_path_arg];;
let ht_bb_used = ht_mt_depth;;

let ht_bb_answer_tac args =
  ht_mt_reg `ht_bb_answer` (fun th -> MATCH_MP_TAC(SPECL args (REWRITE_RULE[ht_bb_answer] th))) THEN
  ASM_REWRITE_TAC[ht_bb_done;HT_BB_GROWTH;HT_MB_EXTENDS];;

let HT_BB_MATCHED = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path i j s goal a.
    D n p g b path s /\ read R10 s = word(LENGTH path) /\ read RIP s = word(pc+660) /\
    read RCX s = word_zx i /\ read RAX s = word_zx j /\
    ht_bin_live 1 n p i /\ ht_bin_live 1 n p j /\
    ht_pgood es (g i) a /\ ht_pgood es (g j) a /\ ht_bb_ask pc D bits mask goal /\
    ht_bb_answer pc D es bits mask n p g b path (g i) goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_reg `ht_bb_ask` (fun th -> MATCH_MP_TAC(SPECL
    (ht_bb_args @ ht_mt_ij @ [`s:x86state`]) (REWRITE_RULE[ht_bb_ask] th))) THEN
  ht_mt_done_tac THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_reg `ht_bb_answer` (fun th -> MATCH_MP_TAC(SPECL
      (ht_bb_np @ [`g:int32->ht_plain_tm`;`c:ht_match_book`;`j:int32`;`t:x86state`])
      (REWRITE_RULE[ht_bb_answer] th))) THEN
  ASM_REWRITE_TAC[HT_BB_GROWTH] THEN MATCH_MP_TAC HT_BB_REF THEN EXISTS_TAC `a:ht_plain_type` THEN
  ht_mt_done_tac);;
