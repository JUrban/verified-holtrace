(* Inference over direct types. Hypotheses are sets of alpha classes.
   The parameter facts supplies the closed premises from the policy
   and the declarations. Each substitution acts on classes directly. *)
needs "../proof/plain_view.ml";;

let ht_plain_eq = new_definition
 `ht_plain_eq ty l r = HVApp (HVApp (HVEq ty) l) r`;;

let ht_plain_abs = new_definition
 `ht_plain_abs x ty b = HVAbs ty (ht_view_close x ty 0 b)`;;

let ht_plain_good = new_definition
 `ht_plain_good sigty schemes t ty <=>
    ht_plain_language sigty schemes t /\ ht_plain_has_type t ty`;;

let ht_plain_replacements = new_definition
 `ht_plain_replacements sigty schemes sub <=>
    !t v. MEM (t,v) sub ==>
       ?x a. v = HVarM (ht_user x) a /\ ht_plain_good sigty schemes t a`;;

let ht_plain_derives_RULES,ht_plain_derives_INDUCT,ht_plain_derives_CASES =
 new_inductive_definition
 `(!p. facts p ==> ht_plain_derives sigty schemes facts {} p) /\
  (!t a. ht_plain_good sigty schemes t a ==>
     ht_plain_derives sigty schemes facts {}
       (ht_plain_eq a (ht_plain_view t) (ht_plain_view t))) /\
  (!t. ht_plain_good sigty schemes t HBoolT ==>
     ht_plain_derives sigty schemes facts {ht_plain_view t} (ht_plain_view t)) /\
  (!x a t b. ht_plain_ok sigty a /\ ht_plain_good sigty schemes t b ==>
     ht_plain_derives sigty schemes facts {}
       (ht_plain_eq b
         (HVApp (ht_plain_abs (ht_user x) a (ht_plain_view t)) (HVFree (ht_user x) a))
         (ht_plain_view t))) /\
  (!h k l m r a.
     ht_plain_derives sigty schemes facts h (ht_plain_eq a l m) /\
     ht_plain_derives sigty schemes facts k (ht_plain_eq a m r)
     ==> ht_plain_derives sigty schemes facts (h UNION k) (ht_plain_eq a l r)) /\
  (!h k f g x y a b.
     ht_plain_derives sigty schemes facts h (ht_plain_eq (HFunT a b) f g) /\
     ht_plain_derives sigty schemes facts k (ht_plain_eq a x y) ==>
     ht_plain_derives sigty schemes facts (h UNION k) (ht_plain_eq b (HVApp f x) (HVApp g y))) /\
  (!h x a b l r.
     ht_plain_derives sigty schemes facts h (ht_plain_eq b l r) /\
     ht_plain_ok sigty a /\ (!u. u IN h ==> ~ht_view_free (ht_user x) a u) ==>
     ht_plain_derives sigty schemes facts h
       (ht_plain_eq (HFunT a b) (ht_plain_abs (ht_user x) a l) (ht_plain_abs (ht_user x) a r))) /\
  (!h k l r.
     ht_plain_derives sigty schemes facts h (ht_plain_eq HBoolT l r) /\
     ht_plain_derives sigty schemes facts k l ==>
     ht_plain_derives sigty schemes facts (h UNION k) r) /\
  (!h k l r.
     ht_plain_derives sigty schemes facts h l /\ ht_plain_derives sigty schemes facts k r ==>
     ht_plain_derives sigty schemes facts ((h DELETE r) UNION (k DELETE l)) (ht_plain_eq HBoolT l r)) /\
  (!h l sub. ht_plain_derives sigty schemes facts h l /\ ht_plain_replacements sigty schemes sub ==>
     ht_plain_derives sigty schemes facts (IMAGE (ht_view_subst sub) h) (ht_view_subst sub l)) /\
  (!h l sub. ht_plain_derives sigty schemes facts h l /\ ALL (\p. ht_plain_ok sigty (FST p)) sub ==>
     ht_plain_derives sigty schemes facts (IMAGE (ht_view_inst sub) h) (ht_view_inst sub l))`;;

let ht_plain_rule n = GEN_ALL (el n (CONJUNCTS (SPEC_ALL ht_plain_derives_RULES)));;
