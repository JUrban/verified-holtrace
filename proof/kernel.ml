(* Resolved HOLTrace instructions. Theorem operands are zero-based distances
   from the latest t. A term or type argument has already been resolved.
   Both substitutions use (replacement, variable), reversing wire pairs. *)
needs "Model/syntax.ml";;

let ht_rule_INDUCT,ht_rule_RECURSION = define_type
 "ht_rule = HRefl term
          | HAssume term
          | HBeta term
          | HTrans num num
          | HComb num num
          | HAbs term num
          | HEqmp num num
          | HDeduct num num
          | HInst num ((term#term)list)
          | HType num ((type#type)list)";;

let ht_get = new_definition
 `ht_get (db:(term list#term)list) i h p <=>
    i < LENGTH db /\ EL i db = (h,p)`;;

let ht_step = new_recursive_definition ht_rule_RECURSION
 `(ht_step (HRefl t) db h p <=>
     welltyped t /\ h = [] /\ p = (t === t)) /\
  (ht_step (HAssume t) db h p <=>
     t has_type Bool /\ h = [t] /\ p = t) /\
  (ht_step (HBeta t) db h p <=>
     ?x ty b. t = Comb (Abs x ty b) (Var x ty) /\ welltyped b /\
              h = [] /\ p = (t === b)) /\
  (ht_step (HTrans i j) db h p <=>
     ?a b l u v r. ht_get db i a (l === u) /\ ht_get db j b (v === r) /\
                   ACONV u v /\ h = TERM_UNION a b /\ p = (l === r)) /\
  (ht_step (HComb i j) db h p <=>
     ?a b f g x y. ht_get db i a (f === g) /\ ht_get db j b (x === y) /\
                   welltyped(Comb f x) /\ h = TERM_UNION a b /\
                   p = (Comb f x === Comb g y)) /\
  (ht_step (HAbs t i) db h p <=>
     ?x ty l r. t = Var x ty /\ ht_get db i h (l === r) /\
                ~(EX (VFREE_IN t) h) /\ p = (Abs x ty l === Abs x ty r)) /\
  (ht_step (HEqmp i j) db h p <=>
     ?a b l m. ht_get db i a (l === p) /\ ht_get db j b m /\
               ACONV l m /\ h = TERM_UNION a b) /\
  (ht_step (HDeduct i j) db h p <=>
     ?a b l r. ht_get db i a l /\ ht_get db j b r /\
               h = TERM_UNION (FILTER ((~) o ACONV r) a)
                              (FILTER ((~) o ACONV l) b) /\ p = (l === r)) /\
  (ht_step (HInst i sub) db h p <=>
     ?a l. ht_get db i a l /\
           (!s t. MEM (t,s) sub ==> ?x ty. s = Var x ty /\ t has_type ty) /\
           h = MAP (VSUBST sub) a /\ p = VSUBST sub l) /\
  (ht_step (HType i tys) db h p <=>
     ?a l. ht_get db i a l /\
           (!s t. MEM (t,s) tys ==> ?x. s = Tyvar x) /\
           h = MAP (INST tys) a /\ p = INST tys l)`;;

let ht_valid = new_definition
 `ht_valid db <=> ALL (\q. FST q |- SND q) db`;;

let HT_GET = prove
 (`!db i h p. ht_valid db /\ ht_get db i h p ==> h |- p`,
  REWRITE_TAC[ht_valid; GSYM ALL_EL; ht_get] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[]);;

let HT_STEP = prove
 (`!r db h p. ht_valid db /\ ht_step r db h p ==> h |- p`,
  MATCH_MP_TAC ht_rule_INDUCT THEN REWRITE_TAC[ht_step] THEN
  REPEAT CONJ_TAC THENL
    map (fun n -> MESON_TAC[HT_GET; el n (CONJUNCTS prove_RULES)])
        [0;5;4;1;2;3;6;7;9;8]);;

(* A successful trace ends at the expected sequent. Empty traces reject. *)
let ht_run = new_recursive_definition list_RECURSION
 `(ht_run [] db goal <=> ht_get db 0 (FST goal) (SND goal)) /\
  (ht_run (CONS ins rest) db goal <=>
    ht_step (FST ins) db (FST(SND ins)) (SND(SND ins)) /\
    ht_run rest (CONS (SND ins) db) goal)`;;

let HT_PRESERVE = prove
 (`!ins db goal. ht_valid db /\ ht_run ins db goal ==> FST goal |- SND goal`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_run] THENL
   [MESON_TAC[HT_GET];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL
       [`CONS (SND (h:ht_rule#term list#term)) db`; `goal:term list#term`]) THEN
    ASM_REWRITE_TAC[ht_valid; ALL] THEN ASM_MESON_TAC[HT_STEP; ht_valid]]);;

let HT_SOUND = prove
 (`!ins h p. ht_run ins [] (h,p) ==> h |- p`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL
    [`ins:(ht_rule#term list#term)list`; `[]:(term list#term)list`;
     `h:term list,p:term`] HT_PRESERVE) THEN
  REWRITE_TAC[ht_valid; ALL]);;
