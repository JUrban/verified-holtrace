(* The producer and consumer use the same local label. Only their
   checked statements connect them. No axioms are permitted. *)
needs "../proof/full_compute.ml";;
needs "../proof/cut_link.ml";;

let ht_cut_compute = ht_language_compute (ht_full_clauses @
  [ht_cut_check;ht_cut_walk;ht_cut_extend;ht_cut_file;ht_cut_fold;ht_cut_end;
   ht_cut_publish;ht_cut_record;ht_cut_key;ht_cut_merge;ht_cut_insert;ht_cut_grants]);;

let ht_cut_bytes s =
  mk_list(List.init (String.length s) (fun i -> mk_small_numeral (Char.code s.[i])),`:num`);;

let ht_cut_prefix = "HOLTrace 1\naA\nb0bool\nb2@!fun\nb2#!fun\nc!=\nd$";;
let ht_cut_source = ht_cut_prefix ^ "x\nR!\ne@@!\ne#!@\nt!\n";;
let ht_cut_export = ht_cut_source ^ "/!EXPORT\n";;
let ht_cut_import x = ht_cut_prefix ^ x ^ "\ne@@!\ne#!@\nX!\nt!\n/!EXPORT\n";;

let ht_cut_test f bs =
  ht_cut_compute (mk_comb(f,mk_list(map ht_cut_bytes bs,`:num list`)));;

let HT_CUT_EXAMPLE = ht_cut_test
  `\files. ht_cut_walk (\n. 0) (\p. F) files [] []`
  [ht_cut_export;ht_cut_import "x"];;

let ht_cut_expect expected th =
  if not (aconv (rand(concl th)) expected) then failwith "incorrect cut reduction";
  th;;

let ht_cut_target =
  `Comb (Comb (Equal (Tyvar "A")) (Var "vx" (Tyvar "A"))) (Var "vx" (Tyvar "A"))`;;

let ht_cut_goal = mk_comb(`ht_cut_check (\n. 0) (\p. F) []`,ht_cut_target);;

let HT_CUT_EXAMPLE_SOUND =
  let files = [ht_cut_export;ht_cut_import "x"] in
  let expected = vsubst [ht_cut_target,`p:term`] `SOME([]:ht_entry list,[p:term;p])` in
  ignore (ht_cut_expect expected HT_CUT_EXAMPLE);
  let check = ht_cut_test ht_cut_goal files in
  MATCH_MP HT_CUT_CHECK_SOUND (ht_cut_expect `SOME([]:ht_entry list)` check);;

let ht_cut_rejections =
  let missing = `NONE:(ht_entry list)option` in
  let goal = ht_cut_goal in
  let reject f bs = ht_cut_expect missing (ht_cut_test f bs) in
  [reject `ht_cut_check (\n. 0) (\p. F) [] (Equal Bool)` [ht_cut_export];
   reject (mk_comb(`ht_cut_check (\n. 0) (\p. F) [HDefine "d" (Equal Bool)]`,ht_cut_target)) [ht_cut_export]] @
  map (reject goal)
   [[];[ht_cut_import "x";ht_cut_export];[ht_cut_source;ht_cut_import "x"];
    [ht_cut_export;ht_cut_import "y"];[ht_cut_export ^ "X!\nt!\n"];
    [ht_cut_export ^ "/!EXPORT\n"];[ht_cut_export ^ "/@BAD\n"];
    [ht_cut_export ^ "R!\n"]];;

let ht_cut_merge_examples =
  let ex t = vsubst [`HDefine "f" (Equal Bool)`,`d:ht_entry`;
                      `HDefine "f" (Equal (Fun Bool Bool))`,`e:ht_entry`] t in
  [ht_cut_expect (ex `SOME [d:ht_entry]`) (ht_cut_compute (ex `ht_cut_merge [d] [d]`));
   ht_cut_expect `NONE:(ht_entry list)option` (ht_cut_compute (ex `ht_cut_merge [d] [e]`))];;

(* Both files introduce the same polymorphic subset type and prove
   the witness independently. The common signature contains one entry. *)
let ht_cut_subset_examples =
  let bs = ht_fixture "../tests/box.50" in
  let walk = ht_cut_test `\files. ht_cut_walk (\n. 3) (\p. F) files [] []` in
  let th = walk [bs;bs] in
  let single = walk [bs] in
  let result = dest_pair (rand (rand (concl single))) in
  let d = hd (dest_list (fst result)) and p = hd (dest_list (snd result)) in
  let expected = vsubst [d,`d:ht_entry`;p,`p:term`] `SOME([d:ht_entry],[p:term;p])` in
  [ht_cut_expect expected th;single];;
