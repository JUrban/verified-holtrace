(* The family tags for +, *, EXP and <= may have different types.
   Extract a single member's recursion predicate and prove its unique
   host solution. HT_HOST_FAMILY then accounts for all tags at once. *)
needs "../proof/host_family.ml";;

let rec ht_arith_encoder ty =
  if ty = `:num` then `ht_ncode (u:ht_cosmos) (e:num->A)` else
  if ty = `:bool` then `ht_bit (u:ht_cosmos)` else
  let a,b = dest_fun_ty ty in
  list_mk_comb(mk_const("ht_fmap",[a,`:B`;b,`:C`]),
    [`u:ht_cosmos`;ht_arith_encoder a;ht_arith_encoder b]);;

let ht_family_parts name op =
  let raw = ht_nat_raw name in
  let sel = lhand(rhs(concl raw)) in
  let f,body = dest_abs(rand(rand sel)) in
  let k,b = dest_abs(rand(rand body)) in
  let x = variant (frees b) `w:A` in
  let arg = list_mk_comb (`ht_uapp (u:ht_cosmos)`,[f;k]) in
  let p = mk_abs(x,subst [x,arg] b) in
  if free_in f p || free_in k p then failwith "tag or family occurs separately";
  raw,rand(rator(rand body)),ht_arith_encoder (type_of op),p;;

let ht_host_test_value d p deps =
  let x = mk_var("g",fst(dest_fun_ty(type_of d))) in
  let code = BETA_CONV(mk_comb(p,mk_comb(d,x))) in
  GEN x (ht_nat_code code (ht_nat_bit0::ht_nat_bit1::deps));;

let ht_arith_test name op deps =
  let _,_,d,p = ht_family_parts name op in
  ht_host_test_value d p deps;;

let HT_REC_ADD = prove
 (`!g:num->num->num.
   ((!n. g 0 n = n) /\ (!m n. g (SUC m) n = SUC(g m n))) <=> g = (+)`,
  GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ADD];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD]]);;

let ht_family_join name op unique deps =
  let raw,s,d,p = ht_family_parts name op in
  let test = ht_host_test_value d p deps in
  let fixed = CONV_RULE (BINDER_CONV (RAND_CONV (RAND_CONV (REWR_CONV unique)))) test in
  let u = `u:ht_cosmos` in
  let ok = hd ht_host_facts in
  let simp = GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 10
    (HT_HOST_SMALL_TAG::HT_EMB_NUM::ht_host_facts @ ht_emb_simps) in
  let prove_fact x = EQT_ELIM(simp x) in
  let family = ISPECL [u;s;d;p;op] HT_HOST_FAMILY in
  let small,emb = match tl(conjuncts(lhand(concl family))) with
    [a;b;_] -> a,b | _ -> failwith "family premises" in
  let fits = prove_fact small in
  let solution = MP family (end_itlist CONJ [ok;fits;prove_fact emb;fixed]) in
  let key = rand(rhs(concl raw)) in
  let value = lhs(concl raw) in
  let n,sort = dest_comb value in
  let belongs = SPECL [rand n;sort] (REWRITE_RULE[ht_sort_values]
      (CONJUNCT1 (REWRITE_RULE[ht_realizes] (last ht_host_facts)))) in
  let space = rand(concl belongs) in
  let eq = AP_THM (AP_TERM `ht_uapp (u:ht_cosmos)` (BETA_RULE solution)) key in
  let reduce = REWRITE_CONV (ht_host_logic @ [ht_domain;ht_num_domain]) THENC simp in
  let same = TRANS (CONV_RULE (RAND_CONV reduce) raw)
                   (CONV_RULE (LAND_CONV reduce) eq) in
  MP (SPECL [u;s;space;value;mk_comb(d,op);key] HT_HOST_TAG)
    (end_itlist CONJ [ok;fits;SPEC sort (MP (SPEC u HT_DOMAIN_SMALL) ok);belongs;same]);;

let ht_host_add = ht_family_join "+" `(+):num->num->num` HT_REC_ADD [];;

let HT_REC_MUL = prove
 (`!g:num->num->num.
   ((!n. g 0 n = 0) /\ (!m n. g (SUC m) n = g m n + n)) <=> g = ( * )`,
  GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN INDUCT_TAC THEN ASM_REWRITE_TAC[MULT];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MULT]]);;

let HT_REC_LE = prove
 (`!g:num->num->bool.
   ((!m. g m 0 <=> m = 0) /\ (!m n. g m (SUC n) <=> m = SUC n \/ g m n)) <=> g = (<=)`,
  GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[LE];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE]]);;

let ht_host_mul = ht_family_join "*" `( * ):num->num->num` HT_REC_MUL [ht_host_add];;
let ht_host_le = ht_family_join "<=" `(<=):num->num->bool` HT_REC_LE [];;

let HT_REC_EXP = prove
 (`!g:num->num->num.
   ((!m. g m 0 = BIT1 0) /\ (!m n. g m (SUC n) = m * g m n)) <=> g = (EXP)`,
  GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[EXP;NUMERAL];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[EXP;NUMERAL]]);;

let ht_host_exp = ht_family_join "EXP" `(EXP):num->num->num` HT_REC_EXP [ht_host_mul];;

let HT_HOST_ADD = GEN_ALL(DISCH ht_host_hyp ht_host_add);;
let HT_HOST_MUL = GEN_ALL(DISCH ht_host_hyp ht_host_mul);;
let HT_HOST_EXP = GEN_ALL(DISCH ht_host_hyp ht_host_exp);;
let HT_HOST_LE = GEN_ALL(DISCH ht_host_hyp ht_host_le);;
