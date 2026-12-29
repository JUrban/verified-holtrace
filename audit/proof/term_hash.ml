(* The named store selects its bucket function by constructor.
   Variables, primitives and opaque symbols use the original interner. *)
needs "../../proof/near_probe.ml";;

let ht_term_hash = new_definition
 `ht_term_hash cap k = if val k < 2 EXP 63 then ht_hash cap k else ht_near cap k`;;

let HT_TERM_HASH_BOUND = prove
 (`!cap k. ht_term_hash cap k < 2 EXP 28`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_term_hash] THEN
  COND_CASES_TAC THEN REWRITE_TAC[HT_HASH_BOUND;HT_NEAR_BOUND]);;

let HT_LOWER_PACK = prove
 (`!tag a b. tag < 2 /\ a < 2 EXP 31 /\ b < 2 EXP 31
     ==> val(ht_pack tag a b) < 2 EXP 63`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HT_PACK_VAL;ARITH_RULE `tag < 2 ==> tag < 4`] THEN ASM_ARITH_TAC);;

let HT_UPPER_PACK = prove
 (`!tag a b. 2 <= tag /\ tag < 4 /\ a < 2 EXP 31 /\ b < 2 EXP 31
     ==> ~(val(ht_pack tag a b) < 2 EXP 63)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[HT_PACK_VAL] THEN ASM_ARITH_TAC);;

let ht_term_bind proof high =
  let args = [`ks:int64 list`;`k:int64`;`base:int64`;`cap:num`;`tbl:int64`;
              `pc:num`;`stack:int64`;`ra:int64`] in
  let test = `val(k:int64) < 2 EXP 63` in
  let bit = if high then mk_neg test else test in
  let rule = SPECL (`ht_term_hash cap`::args) proof in
  let hash = REWRITE_RULE[ASSUME bit] (SPECL [`cap:num`;`k:int64`] ht_term_hash) in
  let th = UNDISCH rule in
  let cond,rest = dest_conj (lhand(concl rule)) in
  GENL args (REWRITE_RULE[IMP_IMP] (DISCH bit (DISCH rest
    (PROVE_HYP (CONJ (SYM hash) (ASSUME rest)) th))));;

let HT_TERM_ATOM = ht_term_bind HT_BIND_GENERAL false;;
let HT_TERM_PAIR = ht_term_bind HT_NEAR_GENERAL true;;
