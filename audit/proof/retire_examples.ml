(* Kernel reductions with a live set that can shrink at any line. *)
needs "../proof/retire.ml";;
needs "../proof/implicit_examples.ml";;

let ht_allowed = new_recursive_definition option_RECURSION
 `(ht_allowed test NONE <=> T) /\ (ht_allowed test (SOME x) <=> test x)`;;

let HT_ALLOWED = prove
 (`!test (x:A option). ht_allowed test x <=> !a. x = SOME a ==> test a`,
  GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[ht_allowed;option_DISTINCT;option_INJ] THEN MESON_TAC[]);;

let HT_SAFE_COMPUTE = prove
 (`!live line ds tys tms db names req.
     ht_safe_line live line (ds,tys,tms,db,names,req) <=>
     (if ht_kind line = 3 then ht_live_request live req else T) /\
     (if HD line = 65 then ht_allowed (\p. live(SND p))
        (ht_full_subset ds tys tms (LENGTH db) (TL line)) else T) /\
     (if HD line = 73 then ht_allowed (ht_live_rule live)
        (ht_read_inference tys tms (LENGTH db) (TL line)) else T)`,
  REWRITE_TAC[ht_safe_line;HT_ALLOWED;FORALL_PAIR_THM] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let ht_sparse_compute = ht_language_compute (ht_full_clauses @
  [ht_implicit_record;ht_implicit_push;ht_implicit_emit;ht_fixed_rule;
   ht_sparse_check;ht_sparse_fold;HT_SAFE_COMPUTE;ht_allowed;ht_live_rule;
   ht_live_request;ht_after_line;ht_live_cons;ht_scrub;ht_retire]);;

let ht_sparse_test keep junk bytes =
  ht_sparse_compute (list_mk_comb (`ht_sparse_check (\p. F)`,
                                   [keep;junk;ht_cut_bytes bytes]));;

let ht_wrong_payload = `\(n:num) i:num. ([]:term list, Equal Bool)`;;
let ht_same_payload = vsubst [ht_cut_target,`p:term`] `\(n:num) i:num. ([]:term list,p:term)`;;

let ht_sparse_ok =
  ht_cut_expect (vsubst [ht_cut_target,`p:term`] `SOME([]:ht_entry list,[]:term list,p:term)`);;

let HT_SPARSE_EXAMPLE = ht_sparse_ok
  (ht_sparse_test `\(n:num) i:num. i = 0` ht_wrong_payload (ht_implicit_prefix ^ "IR!\nIR!\nIV!!\n"));;

let HT_SPARSE_EXAMPLE_SOUND = MATCH_MP HT_SPARSE_SOUND HT_SPARSE_EXAMPLE;;

(* Retire the older of two equal proofs, then set every hint to true.
   After another insertion, slot 1 is live and slot 2 remains retired. *)
let ht_sparse_shift = ht_sparse_test `\n i:num. ~(n = 2) \/ i = 0` ht_same_payload;;
let ht_sparse_three = ht_implicit_prefix ^ "IR!\nIR!\nIR!\n";;
let HT_SPARSE_SHIFT = ht_sparse_ok (ht_sparse_shift (ht_sparse_three ^ "IV@@\n"));;

let ht_sparse_block = "HOLTrace 1 implicit-1\naA\nb0bool\nb2@!fun\nb2#!fun\nc!=\nd$x\n" ^
                      "e@@!\ne#!@\nIR#\nV!!\nt!\n";;
let ht_sparse_latest = ht_sparse_test `\(n:num) i:num. i = 0` ht_same_payload;;
let HT_SPARSE_BLOCK = ht_sparse_ok (ht_sparse_latest (ht_sparse_block ^ "V!!\nt!\n"));;

let ht_sparse_rejections =
  let reject = ht_cut_expect `NONE:(ht_entry list#term list#term)option` in
  map reject
   [ht_sparse_shift (ht_sparse_three ^ "IV##\n");
    ht_sparse_latest (ht_implicit_prefix ^ "IR!\nIR!\nIV@@\n");
    ht_sparse_latest (ht_sparse_block ^ "V@@\nt!\n");
    ht_sparse_latest (ht_sparse_block ^ "S@\nt!\n");
    ht_sparse_latest (ht_sparse_block ^ "T@\nt!\n");
    ht_sparse_test `\n (i:num). ~(n = 1)` ht_same_payload ht_sparse_block;
    ht_sparse_test `\n (i:num). ~(n = 0)` ht_same_payload (ht_implicit_prefix ^ "IR!\n")];;

let ht_sparse_controls =
  let full = ht_sparse_test `\(n:num) (i:num). T` ht_wrong_payload in
  map (fun text -> ht_sparse_ok (full text))
    [ht_sparse_three ^ "IV##\n";ht_implicit_prefix ^ "IR!\nIR!\nIV@@\n";
     ht_sparse_block ^ "V@@\nt!\n";ht_sparse_block ^ "S@\nt!\n";
     ht_sparse_block ^ "T@\nt!\n";ht_sparse_block;ht_implicit_prefix ^ "IR!\n"];;

(* Drop the witness immediately before A. Subsequent lines would not
   need to read that slot again. *)
let ht_sparse_subset =
  let src = ht_fixture "../tests/box.50" in
  let lines = tl (String.split_on_char '\n' src) in
  let bs = String.concat "\n" ("HOLTrace 1 implicit-1" :: lines) in
  let full = ht_sparse_test `\(n:num) (i:num). T` ht_wrong_payload bs in
  let r = rand(concl full) in
  if not (is_comb r && is_const(rator r) && fst(dest_const(rator r)) = "SOME")
  then failwith "box control rejected";
  let rec before_a = function
    [] -> failwith "missing subset declaration"
  | h::t -> if String.starts_with ~prefix:"A" h then List.length t else before_a t in
  let keep = vsubst [mk_small_numeral (before_a lines),`m:num`]
                    `\(n:num) (i:num). ~(n = m)` in
  [full; ht_cut_expect `NONE:(ht_entry list#term list#term)option`
    (ht_sparse_test keep ht_wrong_payload bs)];;
