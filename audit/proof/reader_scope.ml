(* Test membership directly against declarations. Constructing the
   entire symbol list for every constant also allocates the types of
   all subset operations, even for an unrelated symbol. *)
needs "../../proof/request_theorems.ml";;
needs "../../proof/rq_link.ml";;

let HT_READER_SYMBOL = prove
 (`(ht_symbol_instance [] s ty <=> F) /\
   (ht_symbol_instance (CONS (HDefine n t) ds) s ty <=>
      (n = s /\ ht_instance_of (typeof t) ty) \/ ht_symbol_instance ds s ty) /\
   (ht_symbol_instance (CONS (HSubset name k a r vs p) ds) s ty <=>
      (a = s /\ ht_instance_of (Fun (domain (typeof p)) (ht_tyapp k (MAP Tyvar vs))) ty) \/
      (r = s /\ ht_instance_of (Fun (ht_tyapp k (MAP Tyvar vs)) (domain (typeof p))) ty) \/
      ht_symbol_instance ds s ty)`,
  REWRITE_TAC[ht_symbol_instance;ht_symbols;ht_schemes;APPEND;EX;FST;SND]);;

let ht_reader_mark = new_definition
 `ht_reader_mark ds b <=>
    EX (\q. b = Fun (ht_stamp (FST q)) (codomain b) /\
            ht_tail_shape (SND q) (codomain b)) (MAP SND (ht_operators ds))`;;

let HT_READER_MARK = prove
 (`(ht_reader_mark [] b <=> b = Fun (ht_stamp 0) (codomain b) /\ ht_tail_shape 0 (codomain b)) /\
   (ht_reader_mark (CONS (HDefine n t) ds) b <=> ht_reader_mark ds b) /\
   (ht_reader_mark (CONS (HSubset name k a r vs p) ds) b <=>
      (b = Fun (ht_stamp k) (codomain b) /\ ht_tail_shape (LENGTH vs) (codomain b)) \/
      ht_reader_mark ds b)`,
  REWRITE_TAC[ht_reader_mark;ht_operators;ht_tyops;MAP;APPEND;EX;FST;SND]);;

let HT_READER_TYPE =
  PURE_REWRITE_RULE[GSYM ht_reader_mark] (SPEC_ALL HT_TYPE_OK_EVAL);;

let ht_reader_scope rules =
  HT_READER_TYPE :: CONJUNCTS HT_READER_SYMBOL @ CONJUNCTS HT_READER_MARK @
  filter (fun th -> rq_name(lhs(concl th)) <> "ht_symbol_instance") rules;;
