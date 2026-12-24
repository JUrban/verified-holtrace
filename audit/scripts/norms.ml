(* Universal ring part of the 13th cyclotomic norm certificates.
   Keep the same free variables, association, zero coefficients and
   unreduced exponents as CYCLOTOMIC_EXPAND_CONV, for exact reuse. *)

let ht_nr_x = mk_var("_v1",`:A`);;
let ht_nr_plus = mk_binop `ring_add (r:A ring)`;;
let ht_nr_times = mk_binop `ring_mul (r:A ring)`;;
let ht_nr_pow n =
  mk_comb(mk_comb(`ring_pow (r:A ring)`,ht_nr_x),mk_small_numeral n);;
let ht_nr_int n =
  let t = mk_comb(`int_of_num`,mk_small_numeral(abs n)) in
  mk_comb(`ring_of_int (r:A ring)`,
          if n < 0 then mk_comb(`int_neg`,t) else t);;
let ht_nr_phi =
  mk_eq(end_itlist ht_nr_plus (map ht_nr_pow (0--12)),`ring_0 (r:A ring)`);;

let ht_nr_normeq l r =
  TRANS (RING_POLY_UNIVERSAL_CONV l) (SYM(RING_POLY_UNIVERSAL_CONV r));;

let ht_nr_period =
  UNDISCH(NORM_WORD(mk_imp(ht_nr_phi,mk_eq(ht_nr_pow 13,ht_nr_int 1))));;

(* Share x^n = x^(n mod 13) proofs across every certificate. *)
let ht_nr_reduce =
  let table = Hashtbl.create 160 in
  let rec power n =
    try Hashtbl.find table n with Not_found ->
      let m = n - 13 in
      let th0 = ht_nr_normeq (ht_nr_pow n) (ht_nr_times (ht_nr_pow 13) (ht_nr_pow m)) in
      let th1 = AP_THM (AP_TERM `ring_mul (r:A ring)` ht_nr_period) (ht_nr_pow m) in
      let th2 = ht_nr_normeq (rand(concl th1)) (ht_nr_pow m) in
      let th3 = TRANS (TRANS th0 th1) th2 in
      let th = if m < 13 then th3 else TRANS th3 (power m) in
      Hashtbl.add table n th; th in
  let base = mk_comb(`ring_pow (r:A ring)`,ht_nr_x) in
  fun tm ->
    if is_comb tm && rator tm = base then
      let n = dest_small_numeral(rand tm) in
      if n >= 13 then power n else failwith "small power"
    else failwith "not a power";;

let ht_nr_factor cs i =
  end_itlist ht_nr_plus
    (map2 (fun c j -> ht_nr_times (ht_nr_int c) (ht_nr_pow(i*j)))
          cs (0--(length cs - 1)));;

let ht_nr_product left right =
  let th = MK_COMB(AP_TERM `ring_mul (r:A ring)` left,right) in
  CONV_RULE (RAND_CONV
    (RING_POLY_UNIVERSAL_CONV THENC
     ((CHANGED_CONV (ONCE_DEPTH_CONV ht_nr_reduce) THENC
       RING_POLY_UNIVERSAL_CONV) ORELSEC ALL_CONV))) th;;

let ht_nr_target q =
  let rec step n = if n mod 13 = 1 then n else step(n*q) in
  ht_nr_int (step q);;

let ht_nr_prove (q,cs) =
  let factors = map (ht_nr_factor cs) (1--12) in
  let target = ht_nr_target q in
  let reduce = ONCE_DEPTH_CONV ht_nr_reduce THENC RING_POLY_UNIVERSAL_CONV in
  let prod = end_itlist ht_nr_product (map reduce factors) in
  let last = rand(concl prod) in
  let th =
    if last = target then prod else
    TRANS prod (UNDISCH(NORM_WORD(mk_imp(ht_nr_phi,mk_eq(last,target))))) in
  let result = DISCH ht_nr_phi th in
  let expected = mk_imp(ht_nr_phi,mk_eq(end_itlist ht_nr_times factors,target)) in
  if concl result <> expected || hyp result <> [`ring_carrier (r:A ring) = (:A)`]
  then failwith "unexpected norm sequent";
  holtrace_nameonethm ("NORM_"^string_of_int q,result);
  holtrace_cut_check();
  Printf.printf "NORM %d %d %.1f\n%!" q (holtrace_total_bytes()) (Sys.time());
  result;;
