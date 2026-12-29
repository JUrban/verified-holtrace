(* Evaluate exactly the independently reflected definitions and axioms.
   These conversions establish equalities in the object logic. *)
needs "../proof/prior.ml";;

let HT_REALIZED_BODY = prove
 (`!(u:ht_cosmos) i es ops c n b t.
      ht_universe_ok u /\ ht_realizes u i es ops c /\ MEM (HPDefine n b t) es
      ==> !rho. c n (ht_sortof ops rho b) = ht_mean u ops c rho t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_realizes] THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC (SPECL [`u:ht_cosmos`;`ops:num->(A ht_sort)list->A->bool`;
      `c:string->A ht_sort->A`;`rho:string->A ht_sort`] HT_DEFAULTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`ops:num->(A ht_sort)list->A->bool`;
    `c:string->A ht_sort->A`;`rho:string->A ht_sort`;
    `ht_domain (u:ht_cosmos) o ht_sortof ops rho`;`ht_defaults (u:ht_cosmos) ops c rho`]) THEN
  ASM_REWRITE_TAC[HT_KEEPS_REFL] THEN
  DISCH_THEN (MP_TAC o SPEC `HPDefine n b t`) THEN
  ASM_REWRITE_TAC[ht_mean;ht_uentry;ht_defaults;FST;SND;HT_WORLD_NAME]);;

let HT_PIN_EVAL_CONV =
  REPEATC (CHANGED_CONV (REWRITE_CONV [ht_mean;ht_plain_view;ht_view_close;PAIR_EQ;
    injectivity "ht_plain_type";distinctness "ht_plain_type"] THENC
  DEPTH_CONV STRING_EQ_CONV)) THENC
  REWRITE_CONV [ht_veval;ht_view_close;ht_defaults;FST;SND;EL;HD;TL;o_THM;
                ht_sortof;ht_domain;REWRITE_RULE[ht_const;HD] HT_WORLD_NAME];;

let ht_pin_eval name =
  let n,b,t = match snd(strip_comb(ht_pin_entry name)) with
    [n;b;t] -> n,b,t | _ -> failwith "pin" in
  let body = SPECL [`u:ht_cosmos`;`i:A->bool`;`es:ht_plain_entry list`;
   `ops:num->(A ht_sort)list->A->bool`;`c:string->A ht_sort->A`;n;b;t] HT_REALIZED_BODY in
  GEN_ALL (CONV_RULE (RAND_CONV (BINDER_CONV HT_PIN_EVAL_CONV)) body);;

(* Apply the defining equation at arbitrary semantic sorts a,b. *)
let ht_pin_at name =
  let th = SPEC_ALL (ht_pin_eval name) in
  let rho = `\x:string. if x = "A" then (a:A ht_sort) else b` in
  let applied = SPEC rho (UNDISCH th) in
  let simplified = CONV_RULE (DEPTH_CONV BETA_CONV THENC DEPTH_CONV STRING_EQ_CONV)
     applied in
  let cleaned = REWRITE_RULE[] simplified in
  let vars = filter (fun t -> free_in t (concl cleaned)) [`a:A ht_sort`;`b:A ht_sort`] in
  GEN_ALL (DISCH_ALL (GENL vars cleaned));;

let HT_PIN_TRUE_EQ = ht_pin_at "T";;
let HT_PIN_ALL_EQ = ht_pin_at "!";;
let HT_PIN_AND_EQ = ht_pin_at "/\\";;
let HT_PIN_IMP_EQ = ht_pin_at "==>";;
let HT_PIN_EXISTS_EQ = ht_pin_at "?";;
let HT_PIN_FALSE_EQ = ht_pin_at "F";;
let HT_PIN_NOT_EQ = ht_pin_at "~";;
let HT_PIN_INJ_EQ = ht_pin_at "ONE_ONE";;
let HT_PIN_SURJ_EQ = ht_pin_at "ONTO";;
