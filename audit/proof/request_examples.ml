(* The asserted counts and rejections must reduce to closed HOL
   theorems. The verifier takes original traces without the C++ suffix. *)
needs "../proof/request_compute.ml";;
needs "../proof/request_theorems.ml";;

let ht_request_tests =
  let read name = ht_fixture ("../tests/"^name^".50") in
  let header = "HOLTrace 1\n" in
  let first = read "request-first" and later = read "request-next"
  and goals = read "request-goals" and omit = read "omitted" in
  let change s a b = String.concat "\n"
    (map (fun line -> if line = a then b else line) (String.split_on_char '\n' s)) in
  let rebrand s n = change (change (change s "d#T" ("d#"^n))
                                   "C!T" ("C!"^n)) "c%T" ("c%"^n) in
  let box s v = change (change s "aA" ("a"^v))
                       "A#@!]box]pack]unpack]A]" ("A#@!]box]pack]unpack]"^v^"]") in
  let intro = "A#@!]box]pack]unpack]A]" in
  let pruned = read "pack-pruned" in
  let extra = change pruned intro ("A#@!]other]wrap]unwrap]A]\n"^intro) in
  (* End at A. The in-range theorem has the right conclusion, but
     its proof by assumption cannot witness an inhabited type. *)
  let assumed = String.concat "\n" (fst (chop_list 10 (String.split_on_char '\n' pruned))) ^
                "\ne%!#\nU!\nt!!\n"^intro^"\n" in
  let poly name x =
     header^"a"^name^"\nb0bool\nb2 0 1fun\nb2 0 2fun\nc3=\nd0"^x^"\ne2 0 1\ne1 2 1\n" in
  let test name expected g bs =
    let th = ht_request_run g bs in
    let value = rand(concl th) in
    if value <> expected then (print_term value; failwith ("wrong result for "^name));
    print_endline ("REQUEST_TEST "^name^" "^string_of_term value);
    if value = `NONE:num option` then th else ht_request_prove th in
  let ok n = mk_comb(`SOME:num->num option`,mk_small_numeral n) in
  let reject = `NONE:num option` in
  map (fun (n,v,g,bs) -> test n v g bs)
   ["header",ok 0,header,[header];
    "two",ok 2,read "goals",[read "truth"];
    "missing",reject,read "goals",[header];
    "postulate-as-proof",reject,read "goals",[read "goals"];
    "unterminated-X",reject,header^"X!\n",[header];
    "open-type-renaming",ok 1,poly "B" "x"^"X3\nt3\n",[first];
    "free-name",reject,poly "B" "y"^"X3\nt3\n",[first];
    "assumption",reject,poly "A" "x"^"X3\nt3\n",[poly "A" "x"^"U3\nt3 3\n"];
    "alpha",ok 1,read "alpha"^"X!\nt!\n",[change (read "alpha") "d$x" "d$z"];
    "S-capture",ok 1,read "scapture"^"X9\nt9\n",[read "scapture"];
    "T-capture",ok 1,read "tcapture"^"XA\ntA\n",[read "tcapture"];
    "S-hypotheses",ok 0,header,[read "collapse"];
    "T-hypotheses",ok 0,header,[read "tcollapse"];
    "linked-duplicates",ok 2,goals,[first;later];
    "forward-import",reject,goals,[later;first];
    "self-import",reject,goals,[later];
    "missing-import",reject,goals,[first];
    "extra-inference",reject,header,[first^"R1\n"];
    "omitted-C",ok 1,omit^"X!\nt!\n",[omit];
    "basis-alpha",ok 0,header,[change omit "d%p" "d%z"];
    "basis-wrong-name",reject,header,[rebrand omit "F"];
    "conflicting-shared",reject,rebrand omit "foo",[change (rebrand omit "foo") "d%p" "d%q"];
    "axiom-shadow",reject,header,[rebrand omit "ONTO"];
    "pruned-subset",ok 1,read "pack-goals",[pruned];
    "earlier-type",ok 1,read "pack-goals",[extra];
    "counter-renaming",ok 1,box (read "pack-goals") "?1",[box pruned "?75"];
    "conflicting-type",reject,pruned,[change pruned intro "A#@!]box]pack]unwrap]A]"];
    "assumed-witness",reject,header,[assumed];
    "bad-witness",reject,read "pack-goals",[change pruned intro "A#@#]box]pack]unpack]A]"]];;
