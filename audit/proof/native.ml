(* Declarative native HOLTrace reader for pure HOL. Octets are naturals.
   All lines must be consumed. No assumption about producer deduplication. *)
needs "../proof/numbers.ml";;
needs "../proof/kernel.ml";;

let ht_ascii = new_recursive_definition char_RECURSION
 `ht_ascii (ASCII a b c d e f g h) =
   (if a then 128 else 0) + (if b then 64 else 0) +
   (if c then 32 else 0) + (if d then 16 else 0) +
   (if e then 8 else 0) + (if f then 4 else 0) +
   (if g then 2 else 0) + (if h then 1 else 0)`;;

let ht_text = new_definition
 `ht_text name = MAP ht_ascii name`;;

let ht_tyline = new_definition
 `ht_tyline tys line ty <=>
    (?s. ~(s = "") /\ line = CONS 97 (ht_text s) /\ ty = Tyvar s) \/
    (line = ht_text "b0bool" /\ ty = Bool) \/
    (line = ht_text "b0ind" /\ ty = Ind) \/
    (?xs args i j. line = CONS 98 xs /\ ht_magnitude xs 2 args /\
         ht_indices (LENGTH tys) [i;j] args (ht_text "fun") /\
         ty = Fun (EL i tys) (EL j tys))`;;

let ht_tmline = new_definition
 `ht_tmline tys tms line tm <=>
    ?tag args k rest.
      line = CONS tag args /\ ht_index (LENGTH tys) args k rest /\
      tm has_type (EL k tys) /\
      ((tag = 99 /\ ((rest = [61] /\ (?ty. tm = Equal ty)) \/
                     (rest = [64] /\ (?ty. tm = Select ty)))) \/
       (tag = 100 /\ (?s. ~(s = "") /\ rest = ht_text s /\ tm = Var s (EL k tys))) \/
       (?i j. ht_indices (LENGTH tms) [i;j] rest [] /\
             (tag = 101 /\ tm = Comb (EL i tms) (EL j tms) \/
              tag = 102 /\ (?s ty. EL i tms = Var s ty /\
                                   tm = Abs s ty (EL j tms)))))`;;

let HT_TMLINE_TYPED = prove
 (`!tys tms line tm. ht_tmline tys tms line tm ==> welltyped tm`,
  REWRITE_TAC[ht_tmline;welltyped] THEN MESON_TAC[]);;

(* Wire pairs old,new are reversed at the point of resolution. *)
let ht_pairs = new_recursive_definition list_RECURSION
 `(ht_pairs (objs:A list) [] xs <=> xs = []) /\
  (ht_pairs objs (CONS subpair pairs) xs <=>
    ?i j tail. ht_indices (LENGTH objs) [i;j] xs tail /\
               subpair = (EL j objs,EL i objs) /\ ht_pairs objs pairs tail)`;;

let ht_inference = new_definition
 `ht_inference tys tms n line r <=>
    ?tag args. line = CONS tag args /\
     ((?i. ht_indices (LENGTH tms) [i] args [] /\
           (tag = 66 /\ r = HBeta (EL i tms) \/
            tag = 82 /\ r = HRefl (EL i tms) \/
            tag = 85 /\ r = HAssume (EL i tms))) \/
      (?i j. ht_indices n [i;j] args [] /\
           (tag = 69 /\ r = HComb i j \/ tag = 80 /\ r = HEqmp i j \/
            tag = 86 /\ r = HTrans i j \/ tag = 90 /\ r = HDeduct i j)) \/
      (tag = 70 /\ ?i j rest. ht_index (LENGTH tms) args i rest /\
                  ht_indices n [j] rest [] /\ r = HAbs (EL i tms) j) \/
      (?i rest. ht_index n args i rest /\
        (tag = 83 /\ (?sub. ht_pairs tms sub rest /\ r = HInst i sub) \/
         tag = 84 /\ (?sub. ht_pairs tys sub rest /\ r = HType i sub))))`;;

let ht_claim = new_definition
 `ht_claim tms line h p <=>
    ?ids args. line = CONS 116 args /\ ht_indices (LENGTH tms) ids args [] /\
               MAP (\i. EL i tms) ids = APPEND h [p]`;;

(* A pending inference captures its input objects before further
   declarations. Only a t line advances the theorem ID. Names are unique
   and have no authority over the target. *)
let ht_parse = new_recursive_definition list_RECURSION
 `(ht_parse [] tys tms n names pending ins <=>
    pending = NONE /\ ins = []) /\
  (ht_parse (CONS line lines) tys tms n names pending ins <=>
    (?ty. ht_tyline tys line ty /\
          ht_parse lines (CONS ty tys) tms n names pending ins) \/
    (?tm. ht_tmline tys tms line tm /\
          ht_parse lines tys (CONS tm tms) n names pending ins) \/
    (?r. pending = NONE /\ ht_inference tys tms n line r /\
         ht_parse lines tys tms n names (SOME r) ins) \/
    (?r h p tail. pending = SOME r /\ ht_claim tms line h p /\
         ins = CONS (r,h,p) tail /\
         ht_parse lines tys tms (SUC n) names NONE tail) \/
    (?args i name. line = CONS 47 args /\ ht_index n args i name /\
         ~(name = []) /\ ~(MEM name names) /\
         ht_parse lines tys tms n (CONS name names) pending ins))`;;

let ht_octets = new_definition
 `ht_octets lines = APPEND (ht_text "HOLTrace 1")
    (CONS 10 (ITLIST (\l acc. APPEND l (CONS 10 acc)) lines []))`;;

let ht_pure = new_definition
 `ht_pure bs h p <=>
    ?lines ins. bs = ht_octets lines /\
       ALL (ALL (\c. 32 <= c /\ c <= 126)) lines /\
       ht_parse lines [] [] 0 [] NONE ins /\ ht_run ins [] (h,p)`;;

let HT_PURE_SOUND = prove
 (`!bs h p. ht_pure bs h p ==> h |- p`,
  REWRITE_TAC[ht_pure] THEN MESON_TAC[HT_SOUND]);;

(* Check a concrete byte sequence through the general reader. *)
let HT_NATIVE_EXAMPLE = prove
 (`ht_pure [72;79;76;84;114;97;99;101;32;49;10;
           98;48;98;111;111;108;10;100;33;112;10;85;33;10;116;33;33;10]
           [Var "p" Bool] (Var "p" Bool)`,
  REWRITE_TAC[ht_pure] THEN
  EXISTS_TAC `[[98;48;98;111;111;108];[100;33;112];[85;33];[116;33;33]]` THEN
  EXISTS_TAC `[(HAssume(Var "p" Bool),[Var "p" Bool],Var "p" Bool)]` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ht_octets;ht_text;ITLIST;ht_ascii;MAP;APPEND] THEN
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[ALL] THEN CONV_TAC NUM_REDUCE_CONV;
    ONCE_REWRITE_TAC[ht_parse] THEN DISJ1_TAC THEN EXISTS_TAC `Bool` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ht_tyline] THEN DISJ2_TAC THEN DISJ1_TAC THEN
      REWRITE_TAC[ht_text;ht_ascii;MAP] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[ht_parse] THEN DISJ2_TAC THEN DISJ1_TAC THEN
    EXISTS_TAC `Var "p" Bool` THEN CONJ_TAC THENL
     [REWRITE_TAC[ht_tmline] THEN
      MAP_EVERY EXISTS_TAC [`100`;`[33;112]`;`0`;`[112]`] THEN
      REPEAT CONJ_TAC THENL
       [REFL_TAC; REWRITE_TAC[ht_index;ht_short;HD;TL;NOT_CONS_NIL;LENGTH] THEN
         CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[EL;HD;has_type_RULES];
        DISJ2_TAC THEN DISJ1_TAC THEN REWRITE_TAC[] THEN EXISTS_TAC `"p"` THEN
        REWRITE_TAC[NOT_CONS_NIL;EL;HD;ht_text;ht_ascii;MAP] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[ht_parse] THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
    EXISTS_TAC `HAssume(Var "p" Bool)` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ht_inference] THEN MAP_EVERY EXISTS_TAC [`85`;`[33]`] THEN
      REWRITE_TAC[] THEN DISJ1_TAC THEN EXISTS_TAC `0` THEN
      REWRITE_TAC[ht_indices] THEN CONJ_TAC THENL [EXISTS_TAC `[]:num list`;ALL_TAC] THEN
      REWRITE_TAC[ht_index;ht_short;HD;TL;NOT_CONS_NIL;LENGTH;EL] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[ht_parse] THEN REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`HAssume(Var "p" Bool)`;`[Var "p" Bool]`;`Var "p" Bool`;
                         `[]:(ht_rule#term list#term)list`] THEN
    REWRITE_TAC[ht_parse;ht_claim] THEN MAP_EVERY EXISTS_TAC [`[0;0]`;`[33;33]`] THEN
    REWRITE_TAC[ht_indices;MAP;EL;HD;APPEND] THEN
    EXISTS_TAC `[33]` THEN CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `[]:num list`] THEN
    REWRITE_TAC[ht_index;ht_short;HD;TL;NOT_CONS_NIL;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[ht_run;ht_step;ht_get;EL;HD;LENGTH;LT_0;has_type_RULES]]);;

let HT_FINAL_LF = prove
 (`!bs h p. ht_pure bs h p ==> ?prefix. bs = APPEND prefix [10]`,
  let lemma = prove
   (`!lines. ?front. CONS 10 (ITLIST (\l acc. APPEND l (CONS 10 acc)) lines []) =
                      APPEND front [10]`,
    LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THENL
     [EXISTS_TAC `[]:num list` THEN REWRITE_TAC[APPEND];
      FIRST_X_ASSUM (X_CHOOSE_THEN `front:num list` ASSUME_TAC) THEN
      EXISTS_TAC `CONS 10 (APPEND (h:num list) front)` THEN
      ASM_REWRITE_TAC[APPEND;APPEND_ASSOC]]) in
  REWRITE_TAC[ht_pure;ht_octets] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `lines:(num list)list` lemma) THEN
  DISCH_THEN(X_CHOOSE_THEN `front:num list` SUBST1_TAC) THEN
  EXISTS_TAC `APPEND (ht_text "HOLTrace 1") front` THEN REWRITE_TAC[APPEND_ASSOC]);;
