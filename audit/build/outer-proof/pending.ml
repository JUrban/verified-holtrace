(* The pending opcode and operands no longer refer to the current ends
   of growing arrays. Substitution pairs stay in wire order. *)
needs "../outer-proof/operand.ml";;

let ht_packet = new_definition
 `ht_packet nt nm n tag args x y ps <=>
    if tag = 66 \/ tag = 82 \/ tag = 85 then
      ht_abs_index nm args x [] /\ y = 0 /\ ps = []
    else if tag = 69 \/ tag = 80 \/ tag = 86 \/ tag = 90 \/ tag = 70 then
      (?rest. ht_abs_index (if tag = 70 then nm else n) args x rest /\
              ht_abs_index n rest y []) /\ ps = []
    else if tag = 83 \/ tag = 84 then
      (?rest. ht_abs_index n args x rest /\
              ht_abs_pairs (if tag = 83 then nm else nt) ps rest) /\ y = 0
    else F`;;

let ht_saved_rule = new_definition
 `ht_saved_rule tys tms n tag x y ps r <=>
    (tag = 66 /\ (?t. ht_slot tms x t /\ r = HBeta t)) \/
    (tag = 82 /\ (?t. ht_slot tms x t /\ r = HRefl t)) \/
    (tag = 85 /\ (?t. ht_slot tms x t /\ r = HAssume t)) \/
    (tag = 70 /\ (?t j. ht_slot tms x t /\ ht_distance n y j /\ r = HAbs t j)) \/
    (tag = 69 /\ (?i j. ht_distance n x i /\ ht_distance n y j /\ r = HComb i j)) \/
    (tag = 80 /\ (?i j. ht_distance n x i /\ ht_distance n y j /\ r = HEqmp i j)) \/
    (tag = 86 /\ (?i j. ht_distance n x i /\ ht_distance n y j /\ r = HTrans i j)) \/
    (tag = 90 /\ (?i j. ht_distance n x i /\ ht_distance n y j /\ r = HDeduct i j)) \/
    (tag = 83 /\ (?i sub. ht_distance n x i /\ ht_pair_slots tms ps sub /\ r = HInst i sub)) \/
    (tag = 84 /\ (?i sub. ht_distance n x i /\ ht_pair_slots tys ps sub /\ r = HType i sub))`;;

let HT_SAVED_RULE_EXTEND = prove
 (`!tys tms n tag x y ps r.
    ht_saved_rule tys tms n tag x y ps r ==>
      (!ty. ht_saved_rule (CONS ty tys) tms n tag x y ps r) /\
      (!tm. ht_saved_rule tys (CONS tm tms) n tag x y ps r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_saved_rule] THEN
  ht_split_opcode [66;82;85;70;69;80;86;90;83;84] THEN
  MESON_TAC[HT_PAIR_SLOTS_EXTEND;HT_SLOT_EXTEND]);;

let HT_PACKET_SINGLE = prove
 (`!objs:A list. !args f:A->B. !r.
    (?x y ps:(num#num)list. (ht_abs_index (LENGTH objs) args x [] /\ y = 0 /\ ps = []) /\
          (?t. ht_slot objs x t /\ r = f t)) <=>
    (?i. ht_index (LENGTH objs) args i [] /\ r = f (EL i objs))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[HT_ABS_SLOT];ALL_TAC] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC
    [`LENGTH (objs:A list) - 1 - i`;`0`;`[]:(num#num)list`] THEN
  ASM_MESON_TAC[HT_SLOT;HT_TO_ABS]);;

let HT_PACKET_DOUBLE = prove
 (`!n args f:num->num->B. !r.
    (?x y ps:(num#num)list.
      ((?rest. ht_abs_index n args x rest /\ ht_abs_index n rest y []) /\ ps = []) /\
      (?i j. ht_distance n x i /\ ht_distance n y j /\ r = f i j)) <=>
    (?i j. ht_indices n [i;j] args [] /\ r = f i j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_indices] THEN EQ_TAC THENL
   [MESON_TAC[HT_ABS_DISTANCE];ALL_TAC] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC
    [`n - 1 - i`;`n - 1 - j`;`[]:(num#num)list`] THEN
  ASM_MESON_TAC[HT_DISTANCE;HT_TO_ABS]);;

let HT_PACKET_ABS = prove
 (`!objs:A list. !n args f:A->num->B. !r.
    (?x y ps:(num#num)list.
      ((?rest. ht_abs_index (LENGTH objs) args x rest /\ ht_abs_index n rest y []) /\ ps = []) /\
      (?t j. ht_slot objs x t /\ ht_distance n y j /\ r = f t j)) <=>
    (?i j rest. ht_index (LENGTH objs) args i rest /\
                ht_indices n [j] rest [] /\ r = f (EL i objs) j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_indices] THEN EQ_TAC THENL
   [MESON_TAC[HT_ABS_SLOT;HT_ABS_DISTANCE];ALL_TAC] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC
    [`LENGTH (objs:A list) - 1 - i`;`n - 1 - j`;`[]:(num#num)list`] THEN
  ASM_MESON_TAC[HT_SLOT;HT_DISTANCE;HT_TO_ABS]);;

let HT_PACKET_SUB = prove
 (`!objs:A list. !n args f:num->(A#A)list->B. !r.
    (?x y ps.
      ((?rest. ht_abs_index n args x rest /\ ht_abs_pairs (LENGTH objs) ps rest) /\ y = 0) /\
      (?i sub. ht_distance n x i /\ ht_pair_slots objs ps sub /\ r = f i sub)) <=>
    (?i rest. ht_index n args i rest /\ (?sub. ht_pairs objs sub rest /\ r = f i sub))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[HT_ABS_PAIRS;HT_ABS_DISTANCE];ALL_TAC] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`n - 1 - i`;`0`] THEN
  FIRST_ASSUM (X_CHOOSE_THEN `ps:(num#num)list` STRIP_ASSUME_TAC o MATCH_MP HT_PAIRS_ABS) THEN
  EXISTS_TAC `ps:(num#num)list` THEN ASM_MESON_TAC[HT_DISTANCE;HT_TO_ABS]);;

let HT_PACKET = prove
 (`!tys tms n tag args r.
    ht_read_inference tys tms n (CONS tag args) = SOME r <=>
      ?x y ps. ht_packet (LENGTH tys) (LENGTH tms) n tag args x y ps /\
               ht_saved_rule tys tms n tag x y ps r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_READ_INFERENCE;ht_inference;CONS_11;
    GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2] THEN
  REWRITE_TAC[ht_packet;ht_saved_rule] THEN
  ht_split_opcode [66;82;85;70;69;80;86;90;83;84] THEN
  REWRITE_TAC[HT_PACKET_SINGLE;HT_PACKET_DOUBLE;HT_PACKET_ABS;HT_PACKET_SUB] THEN
  REWRITE_TAC[ht_indices;UNWIND_THM1;UNWIND_THM2] THEN MESON_TAC[]);;

let HT_ABS_SLOT_EXISTS = prove
 (`!objs:A list. !xs x ys.
    ht_abs_index (LENGTH objs) xs x ys ==> ?a. ht_slot objs x a`,
  REWRITE_TAC[ht_slot] THEN MESON_TAC[HT_ABS_INDEX;ht_distance]);;

let HT_PAIR_SLOTS_EXIST = prove
 (`!objs:A list. !ps args.
    ht_abs_pairs (LENGTH objs) ps args ==> ?sub. ht_pair_slots objs ps sub`,
  GEN_TAC THEN REWRITE_TAC[ht_pair_slots] THEN LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `[]:(A#A)list` THEN REWRITE_TAC[ALL2];ALL_TAC] THEN
  REWRITE_TAC[ht_abs_pairs] THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (fun th -> FIRST_ASSUM (X_CHOOSE_THEN `sub:(A#A)list` ASSUME_TAC o MATCH_MP th)) THEN
  REPEAT(FIRST_X_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_ABS_SLOT_EXISTS)) THEN
  EXISTS_TAC `CONS (a:A,a':A) sub` THEN ASM_REWRITE_TAC[ALL2;FST;SND]);;

let HT_SAVED_EXISTS = prove
 (`!tys:type list. !tms:term list. !n tag args x y ps.
    ht_packet (LENGTH tys) (LENGTH tms) n tag args x y ps ==>
    ?r. ht_saved_rule tys tms n tag x y ps r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_packet;ht_saved_rule] THEN
  ht_split_opcode [66;82;85;70;69;80;86;90;83;84] THEN
  MESON_TAC[HT_ABS_SLOT_EXISTS;HT_ABS_INDEX;HT_PAIR_SLOTS_EXIST]);;

let HT_QUEUE = prove
 (`!tys:type list. !tms:term list. !db ns tag args x y ps.
    ht_packet (LENGTH tys) (LENGTH tms) (LENGTH db) tag args x y ps ==>
    ?r. ht_advance (CONS tag args) (tys,tms,db,ns,NONE) =
        SOME(tys,tms,db,ns,SOME r) /\
        ht_saved_rule tys tms (LENGTH db) tag x y ps r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM (X_CHOOSE_THEN `r:ht_rule` ASSUME_TAC o MATCH_MP HT_SAVED_EXISTS) THEN
  EXISTS_TAC `r:ht_rule` THEN
  SUBGOAL_THEN `ht_kind (CONS tag args) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM (MP_TAC o CONV_RULE(REWR_CONV(SPEC_ALL ht_packet))) THEN
    REWRITE_TAC[ht_kind;HD] THEN ht_split_opcode [66;82;85;70;69;80;86;90;83;84];
    ALL_TAC] THEN
  SUBGOAL_THEN `ht_read_inference tys tms (LENGTH (db:(term list#term)list)) (CONS tag args) = SOME r`
    ASSUME_TAC THENL [REWRITE_TAC[HT_PACKET] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_advance;ht_bind;ARITH_EQ]);;
