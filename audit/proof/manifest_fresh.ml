(* The untrusted names have to agree with the trace one declaration
   at a time. Freshness follows even when no bodies are pinned. *)
needs "../../proof/manifest_return.ml";;

let ht_mf_key = new_definition
 `ht_mf_key name = MAP (word:num->byte) (ht_text name)`;;

let HT_MF_PRIMITIVES = prove
 (`ht_mf_key "" = [] /\ ht_mf_key "=" = [word 61] /\ ht_mf_key "@" = [word 64]`,
  REWRITE_TAC[ht_mf_key;ht_text;ht_ascii;MAP] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_MF_PREFIX = prove
 (`!prev key rest. ht_mf_unique (APPEND prev (CONS key rest)) ==>
       ht_mf_valid key /\ ~MEM key prev`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_mf_unique;APPEND;MEM;MEM_APPEND] THEN
  ASM_MESON_TAC[]);;

let HT_MF_REVERSE = prove
 (`!xs (a:string). MEM a (REVERSE xs) <=> MEM a xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[REVERSE;MEM;MEM_APPEND] THEN MESON_TAC[]);;

let HT_MF_FRESH = prove
 (`!env name rest. ht_mf_unique
     (APPEND (MAP ht_mf_key (REVERSE (MAP FST env))) (CONS (ht_mf_key name) rest))
    ==> ht_fresh env name`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HT_MF_PREFIX) THEN
  REWRITE_TAC[ht_fresh;ht_mf_valid;MEM_MAP;HT_MF_REVERSE] THEN
  MESON_TAC[HT_MF_PRIMITIVES]);;

let HT_MF_BYTES = prove
 (`!bytes. MAP (word:num->byte) (MAP val (bytes:byte list)) = bytes`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;WORD_VAL]);;

let HT_MF_KEYS = prove
 (`!pins. MAP SND (MAP FST pins) =
     MAP (MAP (word:num->byte)) (MAP FST (MAP ht_pin_text pins))`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;MAP;ht_pin_text;FST;SND;HT_MF_BYTES] THEN
  SIMP_TAC[]);;

let HT_MANIFEST_FRESH = prove
 (`!pins env name rest.
    ht_mf_unique (MAP SND (MAP FST pins)) /\
    MAP FST (MAP ht_pin_text pins) =
       APPEND (MAP ht_text (REVERSE (MAP FST env))) (CONS (ht_text name) rest)
    ==> ht_fresh env name`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_MF_KEYS] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_MF_FRESH THEN EXISTS_TAC `MAP (MAP (word:num->byte)) rest` THEN
  UNDISCH_TAC `ht_mf_unique (MAP (MAP (word:num->byte)) (MAP FST (MAP ht_pin_text pins)))` THEN
  ASM_REWRITE_TAC[MAP_APPEND;MAP] THEN REWRITE_TAC[GSYM MAP_o;o_DEF;GSYM ht_mf_key;ETA_AX]);;
