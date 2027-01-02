(* The traversal invariant has two counts for the live graph. At
   pc+306 the allocation has advanced the cursors one instruction
   block before the corresponding row becomes live. *)
needs "../../proof/bin_build_layout.ml";;

let ht_bb_data = new_definition
 `ht_bb_data nodes nt ctx work st mask es bits table limit leaf var K n p g b path s <=>
    K s /\ ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\
    ht_bin_labels (ht_bin_live 1 n p) g var /\ ht_mb_valid es bits mask (ht_bin_live 1 n p) g b /\
    ht_mm_mem ctx st mask b s /\ ht_mt_path work path s /\ LENGTH path <= 134217728`;;

let ht_bb_hold = new_definition
 `ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K n p g b path s <=>
    ht_bb_data nodes nt ctx work st mask es bits table limit leaf var K n p g b path s /\
    ht_bb_counts ctl n p s /\ ht_bb_feed ctl refs hints s`;;

let ht_bb_env = new_definition
 `ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D <=>
    ht_bb_context pc nodes nt ctx ctl work K /\ ht_bin_leaves leaf /\
    D = ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K`;;

let HT_BB_K = prove
 (`!pc nodes nt ctx ctl work K. ht_bb_context pc nodes nt ctx ctl work K ==>
    !ws s t. K s /\ ht_bb_keep ws s t /\
      (!r. ALL (nonoverlapping r) (ht_bb_zones nodes nt ctx ctl work)
           ==> ALL (nonoverlapping r) ws) ==> K t`,
  REWRITE_TAC[ht_bb_context] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:x86state` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BB_KEEP_MORE THEN
  EXISTS_TAC `ws:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

let ht_bb_ws_ctl = `[(ctl:int64,56)]`;;
let ht_bb_ws_work = `[(work:int64,1073741824)]`;;
let ht_bb_ws_ctx = `[(ctx:int64,1074069568)]`;;
let ht_bb_ws_rows = `[(nodes:int64,2147483648);(nt:int64,536870912)]`;;
let ht_bb_ws_empty = `[]:(int64#num)list`;;

let ht_bb_unpack_layout =
  ht_mt_reg `ht_bb_context` (STRIP_ASSUME_TAC o REWRITE_RULE ht_bb_layout_rules o
      CONJUNCT1 o REWRITE_RULE[ht_bb_context]);;

let ht_bb_transfer ws =
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST [ht_mt_reg `ht_bb_context` (fun th ->
          MATCH_MP_TAC (SPECL [ws;`s:x86state`;`t:x86state`] (MATCH_MP HT_BB_K th)));
    FIRST (map MATCH_MP_TAC [HT_BB_GRAPH_KEEP;HT_BB_BOOK_KEEP;HT_BB_COUNTS_KEEP;
                           HT_BB_FEED_KEEP;HT_BB_PATH_ZONE]) THEN
      MAP_EVERY EXISTS_TAC [ws;`s:x86state`]] THEN
  ASM_REWRITE_TAC[ht_bb_zones;ALLPAIRS;ALL] THEN REPEAT STRIP_TAC THEN
  TRY (FIRST_ASSUM ACCEPT_TAC) THEN NONOVERLAPPING_TAC;;

let HT_BB_CTL_DATA = prove
 (`!pc nodes nt ctx ctl work K st mask es bits table limit leaf var n p g b path s t.
    ht_bb_context pc nodes nt ctx ctl work K /\
    ht_bb_data nodes nt ctx work st mask es bits table limit leaf var K n p g b path s /\
    ht_bb_keep [(ctl,56)] s t ==>
    ht_bb_data nodes nt ctx work st mask es bits table limit leaf var K n p g b path t`,
  REWRITE_TAC[ht_bb_data] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_bb_unpack_layout THEN ht_bb_transfer ht_bb_ws_ctl);;

let HT_BB_HOLD_READ = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path s t. D n p g b path s /\ ht_bb_regs s t ==> D n p g b path t`,
  REWRITE_TAC[ht_bb_env] THEN REPEAT GEN_TAC THEN DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[ht_bb_hold;ht_bb_data] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  HT_BIN_HAVE HT_BB_READ_KEEP THEN ht_bb_transfer ht_bb_ws_empty);;

let ht_bb_begin =
  REWRITE_TAC[ht_bb_env] THEN REPEAT GEN_TAC THEN DISCH_THEN
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[ht_bb_hold] THEN REPEAT GEN_TAC THEN STRIP_TAC;;

let HT_BB_HOLD_CONTROL = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path s t. D n p g b path s /\ ht_bb_control ctl s t /\ ht_bb_feed ctl refs hints t
        ==> D n p g b path t`,
  ht_bb_begin THEN HT_BIN_HAVE HT_BB_CONTROL_ZONE THEN HT_BIN_HAVE HT_BB_CTL_DATA THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_BB_COUNTS_KEEP THEN
  MAP_EVERY EXISTS_TAC [`[(word_add ctl (word 8):int64,48)]`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ALL] THEN NONOVERLAPPING_TAC);;

let HT_BB_HOLD_BUFFER = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path s t. D n p g b path s /\ (ht_bb_depth_frame ctl s t \/ ht_bb_hint_frame ctl s t)
        ==> D n p g b path t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ht_mt_reg `ht_bb_env` (fun th -> MATCH_MP_TAC(MATCH_MP HT_BB_HOLD_CONTROL th)) THEN
  EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[ht_bb_control] THEN
  ht_mt_reg `ht_bb_env` (fun th -> RULE_ASSUM_TAC
   (REWRITE_RULE[last(CONJUNCTS(REWRITE_RULE[ht_bb_env] th));ht_bb_hold])) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  FIRST_ASSUM (fun th -> let fact = tryfind (fun x -> MATCH_MP x th) (CONJUNCTS HT_BB_CTL_KEEP) in
    ASSUME_TAC fact THEN MATCH_MP_TAC HT_BB_FEED_KEEP THEN
    MAP_EVERY EXISTS_TAC [hd(snd(strip_comb(concl fact)));`s:x86state`]) THEN
  ASM_REWRITE_TAC[ALL] THEN NONOVERLAPPING_TAC);;

let HT_BB_HOLD_PUSH = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path s t x y.
    D n p g b path s /\ LENGTH path < 134217728 /\
    ht_bb_push work (word(LENGTH path)) s t /\
    read (memory :> bytes32 (ht_match_pair work (word(LENGTH path)) 0)) t = x /\
    read (memory :> bytes32 (ht_match_pair work (word(LENGTH path)) 4)) t = y
    ==> D n p g b (CONS (x,y) path) t`,
  ht_bb_begin THEN ht_bb_unpack_layout THEN
  ht_mt_reg `ht_bb_data` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_data]) THEN
  HT_BIN_HAVE HT_BB_PUSH_KEEP THEN HT_BIN_HAVE HT_BB_PATH_PUSH THEN
  MP_TAC(SPECL [`work:int64`;`LENGTH(path:(int32#int32)list)`] HT_BB_PUSH_ZONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> FIRST_ASSUM (ASSUME_TAC o MATCH_MP th)) THEN
  ASM_REWRITE_TAC[ht_bb_data;ht_mt_path;LENGTH;ARITH_RULE `SUC k <= n <=> k < n`] THEN ht_bb_transfer ht_bb_ws_work);;

let HT_BB_HOLD_POP = prove
 (`!pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D.
    ht_bb_env pc nodes nt ctx ctl work refs hints st mask es bits table limit leaf var K D ==>
    !n p g b path s x y. D n p g b (CONS (x,y) path) s ==>
      D n p g b path s /\ LENGTH path < 134217728 /\
      read (memory :> bytes32 (ht_match_pair work (word(LENGTH path)) 0)) s = x /\
      read (memory :> bytes32 (ht_match_pair work (word(LENGTH path)) 4)) s = y`,
  ht_bb_begin THEN REWRITE_TAC[ht_bb_data] THEN
  ht_mt_reg `ht_bb_data` (STRIP_ASSUME_TAC o REWRITE_RULE[ht_bb_data;ht_mt_path;LENGTH]) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
