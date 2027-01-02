(* The native theorem row can store a whole formula or two sides. In
   the latter case the type of the left term selects the equality
   constant. Zero as a right side never names a term. *)
needs "../../proof/bin_pair.ml";;

let ht_bt_type = new_definition
 `ht_bt_type t = @a. ht_plain_has_type t a`;;

let HT_BT_UNIQUE = prove
 (`!t a b. ht_plain_has_type t a /\ ht_plain_has_type t b ==> a = b`,
  REWRITE_TAC[GSYM HT_ENCODE_TYPING;GSYM HT_HAS_TYPE] THEN MESON_TAC[HT_ENCODE_INJ]);;

let HT_BT_TYPE = prove
 (`!t a. ht_plain_has_type t a ==> ht_bt_type t = a`,
  REWRITE_TAC[ht_bt_type] THEN MESON_TAC[SELECT_AX;HT_BT_UNIQUE]);;

let HT_BT_GOOD = prove
 (`!es t a. ht_pgood es t a ==> ht_bt_type t = a`,
  REWRITE_TAC[ht_pgood;ht_plain_good] THEN MESON_TAC[HT_BT_TYPE]);;

let HT_BT_ALPHA = prove
 (`!es t u a b. ht_pgood es t a /\ ht_pgood es u b /\
    ht_plain_view t = ht_plain_view u ==> a = b`,
  REWRITE_TAC[ht_pgood;ht_plain_good;GSYM HT_ENCODE_TYPING;GSYM HT_HAS_TYPE;
              GSYM HT_PLAIN_ALPHA;HT_WT] THEN MESON_TAC[ACONV_TYPE;HT_ENCODE_INJ]);;

let HT_BT_ROW = prove
 (`!nodes nt s es bits table limit leaf n p g i.
    ht_bin_graph es bits table limit leaf n p g (ht_bin_rows nodes nt s) /\ ht_bin_live 1 n p i
    ==> ht_bt_type (g i) = table(read (memory :> bytes32 (ht_bin_index nt i)) s) /\
        ht_pgood es (g i) (ht_bt_type (g i)) /\
        ht_bin_filter bits (g i) (read (memory :> bytes64 (ht_bin_slot nodes i 8)) s)`,
  REWRITE_TAC[ht_bin_graph;ht_bin_rows;ht_bin_node;ht_bin_term] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `ht_bin_live 1 n p i`))) THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[HT_BT_GOOD]);;

let ht_bt_sentence = new_definition
 `ht_bt_sentence (g:int32->ht_plain_tm) l r =
    if r = word 0:int32 then ht_plain_view (g l)
    else ht_plain_eq (ht_bt_type (g l)) (ht_plain_view (g l)) (ht_plain_view (g r))`;;

let ht_bt_legal = new_definition
 `ht_bt_legal live (g:int32->ht_plain_tm) l r <=>
    live l /\ (if r = word 0 then ht_bt_type (g l) = HBoolT
               else live r /\ ht_bt_type (g l) = ht_bt_type (g r))`;;

let ht_bh_forms = new_definition
 `ht_bh_forms (g:int32->ht_plain_tm) ids = IMAGE (\i. ht_plain_view (g i)) (set_of_list ids)`;;

let ht_bh_legal = new_definition
 `ht_bh_legal live (g:int32->ht_plain_tm) ids <=>
    !i. MEM i ids ==> live i /\ ht_bt_type (g i) = HBoolT`;;

let HT_BH_FORMS = prove
 (`(!g. ht_bh_forms g [] = {}) /\
   (!g i ids. ht_bh_forms g (CONS i ids) = ht_plain_view (g i) INSERT ht_bh_forms g ids) /\
   (!g ids js. ht_bh_forms g (APPEND ids js) = ht_bh_forms g ids UNION ht_bh_forms g js) /\
   (!g ids. FINITE (ht_bh_forms g ids)) /\
   (!g ids p. p IN ht_bh_forms g ids <=> ?i. MEM i ids /\ p = ht_plain_view (g i))`,
  REWRITE_TAC[ht_bh_forms;set_of_list;SET_OF_LIST_APPEND;IMAGE_CLAUSES;IMAGE_UNION;
              IN_IMAGE;IN_SET_OF_LIST] THEN SIMP_TAC[FINITE_IMAGE;FINITE_SET_OF_LIST] THEN
  MESON_TAC[]);;

let HT_BT_AGREE = prove
 (`!live g next f l r. ht_bb_growth live g next f /\ ht_bt_legal live g l r
    ==> ht_bt_legal next f l r /\ ht_bt_sentence f l r = ht_bt_sentence g l r`,
  REWRITE_TAC[ht_bt_legal;ht_bb_growth;ht_bt_sentence] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let HT_BH_AGREE = prove
 (`!live g next f ids. ht_bb_growth live g next f /\ ht_bh_legal live g ids
    ==> ht_bh_legal next f ids /\ ht_bh_forms f ids = ht_bh_forms g ids`,
  REWRITE_TAC[ht_bh_legal;ht_bb_growth;EXTENSION;HT_BH_FORMS] THEN MESON_TAC[]);;
