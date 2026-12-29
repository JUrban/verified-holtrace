(* The abstract syntax indexes from the newest entry. A pending rule needs
   physical indices from the oldest entry, stable as declarations arrive. *)
needs "../outer-proof/boot.ml";;

let ht_slot = new_definition
 `ht_slot (xs:A list) i x <=> i < LENGTH xs /\ EL (LENGTH xs - 1 - i) xs = x`;;

let HT_SLOT = prove
 (`!xs:A list. !d. d < LENGTH xs ==> ht_slot xs (LENGTH xs - 1 - d) (EL d xs)`,
  REWRITE_TAC[ht_slot] THEN REPEAT STRIP_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let HT_SLOT_EXTEND = prove
 (`!xs:A list. !i x y. ht_slot xs i x ==> ht_slot (CONS y xs) i x`,
  REWRITE_TAC[ht_slot;LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `SUC (LENGTH (xs:A list)) - 1 - i = SUC (LENGTH xs - 1 - i)` SUBST1_TAC THENL
   [ASM_ARITH_TAC;ASM_REWRITE_TAC[EL;TL]]);;

let HT_SLOT_READ = prove
 (`!xs:A list. !R ws base s i x.
    ht_slot xs i x /\ ht_entries R xs ws /\ ht_arena base ws s ==>
    R x (read (memory :> bytes64 (word_add base (word(8 * i)))) s)`,
  REWRITE_TAC[ht_slot;ht_entries;ht_arena] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (xs:A list) - 1 - i < LENGTH xs /\
                LENGTH (ws:int64 list) - 1 - (LENGTH xs - 1 - i) = i` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `LENGTH (xs:A list) - 1 - i`) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let ht_abs_index = new_definition
 `ht_abs_index n xs x ys <=>
    ?d. ht_index n xs d ys /\ x = n - 1 - d`;;

let ht_decode_slot = new_definition
 `ht_decode_slot n xs =
    ht_bind (ht_read_index n xs) (\p. SOME(n - 1 - FST p,SND p))`;;

let HT_DECODE_SLOT = prove
 (`!n xs x ys. ht_decode_slot n xs = SOME(x,ys) <=> ht_abs_index n xs x ys`,
  REWRITE_TAC[ht_decode_slot;ht_abs_index;HT_BIND;HT_READ_INDEX;EXISTS_PAIR_THM;
              FST;SND;option_INJ;PAIR_EQ] THEN MESON_TAC[]);;

let ht_distance = new_definition
 `ht_distance n x d <=> x < n /\ n - 1 - x = d`;;

let HT_ABS_INDEX = prove
 (`!n xs x ys. ht_abs_index n xs x ys ==>
     ?d. ht_index n xs d ys /\ ht_distance n x d`,
  REWRITE_TAC[ht_abs_index;ht_distance] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `d:num` THEN FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_INDEX) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_ABS_SLOT = prove
 (`!objs:A list. !xs x ys t.
     ht_abs_index (LENGTH objs) xs x ys /\ ht_slot objs x t ==>
     ?d. ht_index (LENGTH objs) xs d ys /\ t = EL d objs`,
  REWRITE_TAC[ht_slot] THEN MESON_TAC[HT_ABS_INDEX;ht_distance]);;

let HT_ABS_DISTANCE = prove
 (`!n xs x ys d.
     ht_abs_index n xs x ys /\ ht_distance n x d ==> ht_index n xs d ys`,
  MESON_TAC[HT_ABS_INDEX;ht_distance]);;

let ht_pair_slots = new_definition
 `ht_pair_slots (objs:A list) slots sub <=>
    ALL2 (\p q. ht_slot objs (FST p) (SND q) /\ ht_slot objs (SND p) (FST q)) slots sub`;;

let HT_PAIR_SLOTS_EXTEND = prove
 (`!objs:A list. !slots sub t. ht_pair_slots objs slots sub ==>
                      ht_pair_slots (CONS t objs) slots sub`,
  GEN_TAC THEN REWRITE_TAC[ht_pair_slots] THEN LIST_INDUCT_TAC THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ALL2] THEN ASM_MESON_TAC[HT_SLOT_EXTEND]);;

let ht_abs_pairs = new_recursive_definition list_RECURSION
 `(ht_abs_pairs n [] xs <=> xs = []) /\
  (ht_abs_pairs n (CONS p ps) xs <=>
    ?ys zs. ht_abs_index n xs (FST p) ys /\ ht_abs_index n ys (SND p) zs /\
            ht_abs_pairs n ps zs)`;;

let HT_ABS_PAIRS = prove
 (`!objs:A list. !slots sub xs.
    ht_abs_pairs (LENGTH objs) slots xs /\ ht_pair_slots objs slots sub ==>
    ht_pairs objs sub xs`,
  GEN_TAC THEN REWRITE_TAC[ht_pair_slots] THEN LIST_INDUCT_TAC THEN
  X_GEN_TAC `sub:(A#A)list` THEN
  STRUCT_CASES_TAC (ISPEC `sub:(A#A)list` list_CASES) THEN
  REWRITE_TAC[ALL2;ht_abs_pairs;ht_pairs] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ht_indices] THEN
  REPEAT(FIRST_X_ASSUM (fun th -> FIRST_ASSUM (fun h ->
     STRIP_ASSUME_TAC (MATCH_MP HT_ABS_SLOT (CONJ th h))))) THEN
  MAP_EVERY EXISTS_TAC [`d':num`;`d:num`;`zs:num list`] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[PAIR];ASM_MESON_TAC[]]);;

let HT_DISTANCE = prove
 (`!n d. d < n ==> ht_distance n (n - 1 - d) d`,
  REWRITE_TAC[ht_distance] THEN ARITH_TAC);;

let HT_TO_ABS = prove
 (`!n xs d ys. ht_index n xs d ys ==> ht_abs_index n xs (n - 1 - d) ys /\ d < n`,
  REWRITE_TAC[ht_abs_index] THEN MESON_TAC[HT_INDEX]);;

let HT_PAIRS_ABS = prove
 (`!objs:A list. !sub xs. ht_pairs objs sub xs ==>
    ?slots. ht_abs_pairs (LENGTH objs) slots xs /\ ht_pair_slots objs slots sub`,
  GEN_TAC THEN REWRITE_TAC[ht_pair_slots] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_pairs;ht_indices] THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `[]:(num#num)list` THEN
    ASM_REWRITE_TAC[ht_abs_pairs;ALL2];ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun th -> FIRST_ASSUM (X_CHOOSE_THEN `slots:(num#num)list` STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  EXISTS_TAC `CONS (LENGTH (objs:A list) - 1 - i,LENGTH objs - 1 - j) slots` THEN
  ASM_REWRITE_TAC[ht_abs_pairs;ALL2;FST;SND] THEN
  ASM_MESON_TAC[HT_SLOT;HT_TO_ABS]);;
