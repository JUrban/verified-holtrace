(* A separate comparison policy for the pure checker. Keep the claimed
   syntax as the input to later rules. In particular B still inspects a
   named binder, and checking the final requested statement is exact. *)
needs "../proof/calculate.ml";;

let ht_unique_hyps = new_recursive_definition list_RECURSION
 `(ht_unique_hyps [] <=> T) /\
  (ht_unique_hyps (CONS p ps) <=> ~EX (ACONV p) ps /\ ht_unique_hyps ps)`;;

let ht_matches = new_definition
 `ht_matches (h,p) (k,q) <=>
     ALL (\t. ht_wt t /\ typeof t = Bool) (CONS q k) /\
     ht_unique_hyps k /\ ACONV p q /\
     ALL (\t. EX (ACONV t) k) h /\
     ALL (\u. EX (\t. ACONV t u) h) k`;;

let ht_set_step = new_definition
 `ht_set_step r db claim <=>
    ht_bind (ht_eval r db) (\got. SOME(ht_matches got claim)) = SOME T`;;

let HT_SET_STEP = prove
 (`!r db claim. ht_set_step r db claim <=>
     ?h p. ht_step r db h p /\ ht_matches (h,p) claim`,
  REWRITE_TAC[ht_set_step;HT_BIND;EXISTS_PAIR_THM;HT_EVAL;option_INJ]);;

let ht_set_replay = new_recursive_definition list_RECURSION
 `(ht_set_replay [] db = ht_lookup db 0) /\
  (ht_set_replay (CONS ins rest) db =
     if ht_set_step (FST ins) db (SND ins)
     then ht_set_replay rest (CONS (SND ins) db) else NONE)`;;

let ht_set_check = new_definition
 `ht_set_check bs = ht_bind (ht_resolve bs) (\ins. ht_set_replay ins [])`;;

(* A syntactic calculus with the ten Model rules and a single explicit
   change of sequent representatives. The latter is validated separately. *)
let ht_derives_RULES,ht_derives_INDUCT,ht_derives_CASES = new_inductive_definition
 `(!r db h p.
      (!i a b. ht_get db i a b ==> ht_derives a b) /\ ht_step r db h p
      ==> ht_derives h p) /\
  (!h p k q. ht_derives h p /\ ht_matches (h,p) (k,q) ==> ht_derives k q)`;;

let ht_set_valid = new_definition
 `ht_set_valid db <=> ALL (\q. ht_derives (FST q) (SND q)) db`;;

let HT_SET_GET = prove
 (`!db i h p. ht_set_valid db /\ ht_get db i h p ==> ht_derives h p`,
  REWRITE_TAC[ht_set_valid;GSYM ALL_EL;ht_get] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[]);;

let HT_SET_EXTEND = prove
 (`!db r claim. ht_set_valid db /\ ht_set_step r db claim
                ==> ht_set_valid (CONS claim db)`,
  REWRITE_TAC[FORALL_PAIR_THM;HT_SET_STEP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ht_set_valid;ALL] THEN
  ASM_MESON_TAC[ht_derives_RULES;HT_SET_GET;ht_set_valid]);;

let HT_SET_PRESERVE = prove
 (`!ins db h p. ht_set_valid db /\ ht_set_replay ins db = SOME(h,p)
                ==> ht_derives h p`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_set_replay;HT_LOOKUP;HT_OPTION_GUARD]
  THENL [MESON_TAC[HT_SET_GET];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `CONS (SND (h:ht_rule#term list#term)) db`) THEN
  ASM_MESON_TAC[HT_SET_EXTEND]);;

let HT_SET_SOUND = prove
 (`!bs h p. ht_set_check bs = SOME(h,p) ==> ht_derives h p`,
  REWRITE_TAC[ht_set_check;HT_BIND] THEN
  MESON_TAC[HT_SET_PRESERVE;ht_set_valid;ALL]);;
