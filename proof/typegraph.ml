(* The same x86 dictionary operation can intern types in a separate arena.
   Its function-type key contains canonical domain and range IDs. *)
needs "../../proof/node.ml";;

let ht_tyshape = new_recursive_definition type_RECURSION
 `(ht_tyshape names types Bool tag a b <=>
      tag = 0 /\ a = 0 /\ b = 0) /\
  (ht_tyshape names types Ind tag a b <=>
      tag = 0 /\ a = 0 /\ b = 1) /\
  (ht_tyshape names types (Tyvar s) tag a b <=>
      tag = 1 /\ names a s /\ b = 0) /\
  (ht_tyshape names types (Fun x y) tag a b <=>
      tag = 2 /\ types a x /\ types b y)`;;

let ht_tykey = new_definition
 `ht_tykey names types k ty <=>
    ?tag a b. tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\
              ht_tyshape names types ty tag a b /\ k = ht_pack tag a b`;;

let HT_TYSHAPE_DECODE = prove
 (`!names types t u tag a b.
    ht_codes names /\ ht_codes types /\
    ht_tyshape names types t tag a b /\ ht_tyshape names types u tag a b ==>
    t = u`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `t:type` (cases "type")) THEN
  STRUCT_CASES_TAC (SPEC `u:type` (cases "type")) THEN
  REWRITE_TAC[ht_codes;ht_tyshape;type_INJ;type_DISTINCT] THEN
  REPEAT STRIP_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THEN
  ASM_MESON_TAC[]);;

let HT_TYSHAPE_ENCODE = prove
 (`!names types t tag a b tag' a' b'.
    ht_codes names /\ ht_codes types /\
    ht_tyshape names types t tag a b /\ ht_tyshape names types t tag' a' b' ==>
    tag = tag' /\ a = a' /\ b = b'`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `t:type` (cases "type")) THEN
  REWRITE_TAC[ht_codes;ht_tyshape] THEN MESON_TAC[]);;

let HT_TYKEY_EXTEND = prove
 (`!names types k t names' types'.
    ht_tykey names types k t /\
    (!i x. names i x ==> names' i x) /\ (!i x. types i x ==> types' i x) ==>
    ht_tykey names' types' k t`,
  REWRITE_TAC[ht_tykey] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`tag:num`;`a:num`;`b:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC (SPEC `t:type` (cases "type")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_tyshape]) THEN
  REWRITE_TAC[ht_tyshape] THEN ASM_MESON_TAC[]);;

let HT_TY_CODEC = prove
 (`!names. ht_codes names ==> ht_codec (ht_tykey names)`,
  REWRITE_TAC[ht_codec] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_tykey] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `tag:num = tag' /\ a:num = a' /\ b:num = b'` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC HT_PACK_INJ THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[HT_TYSHAPE_DECODE]];
    REWRITE_TAC[ht_tykey] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `tag:num = tag' /\ a:num = a' /\ b:num = b'` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[HT_TYSHAPE_ENCODE];ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HT_TYKEY_EXTEND THEN
    MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`nodes:num->type->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let HT_TYPE_NODE = prove
 (`!names types t ks tag a b base cap tbl pc stack ra.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\
    ht_tyshape names types t tag a b /\
    tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31 /\
    cap < 2 EXP 31 /\
    nonoverlapping (base,16*cap) (tbl,8*(2 EXP 28)) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_node_mc);(stack,16)]
                              [(base,16*cap);(tbl,8*(2 EXP 28))]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_node_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = word b /\
           C_ARGUMENTS [base;word(LENGTH ks);word cap;tbl;word tag;word a] s /\
           ht_dictionary (ht_hash cap) cap base tbl (2 EXP 28) ks s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (if val(read RAX s) = 0 then
       ~MEM (ht_pack tag a b) ks /\ LENGTH ks = cap /\ ht_dictionary (ht_hash cap) cap base tbl (2 EXP 28) ks s
     else
       ?ks' types'. ht_dictionary (ht_hash cap) cap base tbl (2 EXP 28) ks' s /\
             ht_graph (ht_tykey names) types' ks' /\ types' (val(read RAX s)) t /\
             LENGTH ks' = (if MEM (ht_pack tag a b) ks then LENGTH ks else SUC(LENGTH ks)) /\
             (!i x. types i x ==> types' i x)))
      (MAYCHANGE [RIP;RSP;RAX;RDX;RCX;R8;R9;R10] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add tbl (word(8*ht_hash cap (ht_pack tag a b))))] ,,
       MAYCHANGE [memory :> bytes(base,16*cap)])`,
  REWRITE_TAC[ht_dictionary] THEN REPEAT STRIP_TAC THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
         ht_intern_result (ht_hash cap) ks base tbl (2 EXP 28) (ht_intern (ht_hash cap) cap ks (ht_pack tag a b)) s` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC (REWRITE_RULE[ht_dictionary] HT_GRAPH_INTERN_POST) THEN
    ASM_SIMP_TAC[ht_tykey;HT_TY_CODEC] THEN MAP_EVERY EXISTS_TAC [`tag:num`;`a:num`;`b:num`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_NODE_SUBROUTINE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let HT_RECORD_READ = prove
 (`!ks hash base s i k.
    ht_storage hash ks base s /\ MEM (i,k) (ht_records ks) ==>
    read (memory :> bytes64 (word_add base (word(16*i)))) s = k`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_records;MEM;PAIR_EQ;HT_STORAGE_CONS] THEN
  ASM_MESON_TAC[]);;

(* Read-only users do not need to know how the writer selects buckets. *)
let ht_key_reads = new_definition
 `ht_key_reads ks base s <=>
    !i k. i < LENGTH ks /\ MEM (i,k) (ht_records ks) ==>
       read (memory :> bytes64 (word_add base (word(16*i)))) s = k`;;

let HT_KEYS_READ = prove
 (`!ks base s i k.
    ht_key_reads ks base s /\ MEM (i,k) (ht_records ks) ==>
    read (memory :> bytes64 (word_add base (word(16*i)))) s = k`,
  MESON_TAC[ht_key_reads;HT_RECORD_BOUND]);;

let HT_STORAGE_READS = prove
 (`!hash ks base s. ht_storage hash ks base s ==> ht_key_reads ks base s`,
  MESON_TAC[ht_key_reads;HT_RECORD_READ]);;


let HT_TYPE_READ = prove
 (`!names types ks f ft base s.
    ht_graph (ht_tykey names) types ks /\ types f ft /\ ht_key_reads ks base s
    ==> ht_tykey names types
      (read (memory :> bytes64 (word_add base (word(16*(f-1))))) s) ft`,
  REWRITE_TAC[ht_graph] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`f:num`;`ft:type`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[SUC_SUB1] THEN
  ASM_MESON_TAC[HT_KEYS_READ]);;

let HT_FUN_READ = prove
 (`!names types ks f x y ft xt yt base s.
    ht_codes names /\ ht_graph (ht_tykey names) types ks /\ LENGTH ks < 2 EXP 31 /\
    types f ft /\ types x xt /\ types y yt /\ ht_key_reads ks base s
    ==> (read (memory :> bytes64 (word_add base (word(16*(f-1))))) s =
         ht_pack 2 x y <=> ft = Fun xt yt)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ht_tykey names types (ht_pack 2 x y) (Fun xt yt)` ASSUME_TAC THENL
   [REWRITE_TAC[ht_tykey] THEN MAP_EVERY EXISTS_TAC [`2`;`x:num`;`y:num`] THEN
    ASM_REWRITE_TAC[ht_tyshape;ARITH_RULE `2 < 4`] THEN ASM_MESON_TAC[HT_GRAPH_BOUND;LET_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `ht_tykey names types
      (read (memory :> bytes64 (word_add base (word(16*(f-1))))) s) ft` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_TYPE_READ THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ht_codes (types:num->type->bool) /\ ht_codec (ht_tykey names)` MP_TAC THENL
   [ASM_MESON_TAC[ht_graph;HT_TY_CODEC];ALL_TAC] THEN
  REWRITE_TAC[ht_codec] THEN ASM_MESON_TAC[]);;
