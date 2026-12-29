(* Only the axiom symbols actually declared in the proof need a
   standard definition. The VM reads every manifest name. The engine
   checks that each introduced symbol occupies its own manifest row. *)
needs "../../proof/request_names.ml";;

let ht_intro_cover = new_definition
 `ht_intro_cover plan names <=>
    ALL (\n. MEM n (MAP FST (ht_symbols plan)) \/ ~MEM (ht_text n) names)
        ht_axiom_names`;;

let ht_intro_basis = new_definition
 `ht_intro_basis plan ds <=>
    ALL (\n. MEM n (MAP FST (ht_symbols ds)) ==> MEM n (MAP FST (ht_symbols plan)))
        ht_axiom_names`;;

let HT_INTRO_COVER = prove
 (`!plan names. ALL (\n. MEM n (MAP FST (ht_symbols plan))) ht_axiom_names
               ==> ht_intro_cover plan names`,
  REWRITE_TAC[ht_intro_cover;GSYM ALL_MEM] THEN MESON_TAC[]);;

let HT_INTRO_EMPTY = prove
 (`!plan. ht_intro_basis plan []`,REWRITE_TAC[ht_intro_basis;ht_symbols;MAP;MEM;GSYM ALL_MEM]);;

let ht_intro_split = new_recursive_definition num_RECURSION
 `(ht_intro_split 0 files = ([],files:(num list)list)) /\
  (ht_intro_split (SUC n) files =
     let q = ht_intro_split n (TL files) in (CONS (HD files) (FST q),SND q))`;;

let HT_INTRO_SPLIT = prove
 (`!names files. ht_intro_split (LENGTH names) (APPEND names files) = (names,files)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH;APPEND;ht_intro_split;HD;TL;LET_DEF;LET_END_DEF;FST;SND]);;

let HT_INTRO_EVAL = prove
 (`!n files. ht_intro_split n files =
    if n = 0 then ([],files) else
    let q = ht_intro_split (n-1) (TL files) in (CONS (HD files) (FST q),SND q)`,
  INDUCT_TAC THEN REWRITE_TAC[ht_intro_split;NOT_SUC;SUC_SUB1]);;
