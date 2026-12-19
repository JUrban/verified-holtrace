(* Reflect the host statements straight into direct types. The
   cross-checks below cover every field of the encoded specification. *)
needs "../proof/full_fermat.ml";;
needs "../proof/plain_theory.ml";;

let rec ht_reflect_plain_type index ty =
  if is_vartype ty then mk_comb(`HVarT`,mk_string(dest_vartype ty)) else
  match dest_type ty with
  | "bool",[] -> `HBoolT`
  | "fun",[a;b] ->
      list_mk_comb(`HFunT`,map (ht_reflect_plain_type index) [a;b])
  | n,args ->
      let k = match n with
        | "ind" -> 0 | "prod" -> 1 | "num" -> 2 | _ -> index n in
      list_mk_comb(`HAppT`,[mk_small_numeral k;
        mk_list(map (ht_reflect_plain_type index) args,`:ht_plain_type`)]);;

let rec ht_reflect_plain_term index tm =
  let tycode = ht_reflect_plain_type index and encode = ht_reflect_plain_term index in
  if is_var tm then
    let x,ty = dest_var tm in list_mk_comb(`HVarM`,[mk_string ("v"^x);tycode ty])
  else if is_const tm then
    match dest_const tm with
    | "=",ty -> mk_comb(`HEqM`,tycode (fst(dest_fun_ty ty)))
    | "@",ty -> mk_comb(`HSelM`,tycode (snd(dest_fun_ty ty)))
    | x,ty -> list_mk_comb(`HVarM`,[mk_string ("c"^x);tycode ty])
  else if is_comb tm then
    let f,a = dest_comb tm in list_mk_comb(`HAppM`,[encode f;encode a])
  else let v,b = dest_abs tm in
    let x,ty = dest_var v in
    list_mk_comb(`HAbsM`,[mk_string ("v"^x);tycode ty;encode b]);;

let ht_pflt_unexpected name = failwith ("unexpected type in FLT specification: "^name);;
let ht_pflt_type = ht_reflect_plain_type ht_pflt_unexpected;;
let ht_pflt_term = ht_reflect_plain_term ht_pflt_unexpected;;

let ht_pflt_goal = new_definition
 (let tm = `!(n:num) (x:num) (y:num) (z:num).
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n)` in
  mk_eq(`ht_pflt_goal:ht_plain_tm`,ht_pflt_term tm));;

let ht_pflt_axioms = new_definition
 (let ax th tm =
    if dest_thm th <> ([],tm) then failwith "unexpected host axiom";
    ht_pflt_term tm in
  mk_eq(`ht_pflt_axioms:ht_plain_tm list`,
    mk_list([ax ETA_AX `!t:A->B. (\x. t x) = t`;
             ax SELECT_AX `!P (x:A). P x ==> P((@) P)`;
             ax INFINITY_AX `?f:ind->ind. ONE_ONE f /\ ~(ONTO f)`],`:ht_plain_tm`)));;

let ht_pflt_plan = new_definition
 (let constant name =
    let def = find (fun t -> fst(dest_const(lhs(concl t))) = name) (definitions()) in
    let l,r = dest_eq(concl def) in
    if hyp def <> [] || type_of l <> type_of r then failwith "unexpected definition";
    list_mk_comb(`HPDefine`,[mk_string name;ht_pflt_type (type_of r);ht_pflt_term r]) in
  let subset head p =
    let b,_ = dest_fun_ty (type_of p) in
    list_mk_comb(head,[ht_pflt_type b;ht_pflt_term p]) in
  let prod = subset `HPSubset "prod" 1 "ABS_prod" "REP_prod" ["A";"B"]`
      `\x. ?(a:A) (b:B). x = mk_pair a b`
  and num = subset `HPSubset "num" 2 "mk_num" "dest_num" []` `NUM_REP` in
  let entries =
    map constant ["T";"/\\";"==>";"!";"?";"\\/";"F";"~";"mk_pair"] @
    [prod] @ map constant [",";"ONE_ONE";"ONTO";"IND_SUC";"IND_0";"NUM_REP"] @
    [num] @ map constant ["_0";"SUC";"NUMERAL";"BIT0";"BIT1";"+";"*";"EXP";"<="] in
  mk_eq(`ht_pflt_plan:ht_plain_entry list`,mk_list(rev entries,`:ht_plain_entry`)));;

let HT_PFLT_GOAL = prove
 (`ht_decode_tm ht_flt_goal = ht_pflt_goal`,
  GEN_REWRITE_TAC RAND_CONV [GSYM HT_DECODE_TM] THEN
  REWRITE_TAC[ht_flt_goal;ht_pflt_goal;ht_encode_tm;ht_encode_type]);;

let HT_PFLT_AXIOMS = prove
 (`MAP ht_decode_tm ht_flt_axioms = ht_pflt_axioms`,
  REWRITE_TAC[ht_flt_axioms;ht_pflt_axioms;MAP;CONS_11] THEN REPEAT CONJ_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM HT_DECODE_TM] THEN
  REWRITE_TAC[ht_encode_tm;ht_encode_type]);;

let HT_PFLT_PLAN = prove
 (`MAP ht_translate ht_flt_plan = ht_pflt_plan`,
  REWRITE_TAC[ht_flt_plan;ht_pflt_plan;MAP;CONS_11;ht_translate;injectivity "ht_plain_entry"] THEN
  REPEAT CONJ_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM HT_DECODE_TM;GSYM HT_DECODE_ENCODE] THEN
  REWRITE_TAC[ht_encode_tm;ht_encode_type;typeof;domain;codomain]);;

let HT_PFLT_POLICY = prove
 (`IMAGE ht_decode_tm ht_flt_policy = set_of_list ht_pflt_axioms`,
  REWRITE_TAC[GSYM HT_PFLT_AXIOMS;SET_OF_LIST_MAP] THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION;IN_SET_OF_LIST;IN;ht_flt_policy]);;

let ht_pflt_result = new_definition
 `ht_pflt_result es <=>
    ht_ptheory (set_of_list ht_pflt_axioms) es /\
    (!d. MEM d ht_pflt_plan ==> MEM d es) /\
    ht_pgood es ht_pflt_goal HBoolT /\ ht_pclosed ht_pflt_goal /\
    ht_pderives (set_of_list ht_pflt_axioms) es {} (ht_plain_view ht_pflt_goal)`;;

let HT_PFLT_DERIVED = prove
 (`!ds. ht_flt_context ds /\ ht_xproof ht_flt_policy ds [] ht_flt_goal
        ==> ht_pflt_result (MAP ht_translate ds)`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_FLT_SLICE) THEN
  UNDISCH_TAC `ht_flt_context ds` THEN REWRITE_TAC[ht_flt_context;ht_retains] THEN STRIP_TAC THEN
  REWRITE_TAC[ht_pflt_result] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM HT_PFLT_POLICY;HT_TRANSLATE_THEORY];
    REWRITE_TAC[GSYM HT_PFLT_PLAN;MEM_MAP] THEN ASM_MESON_TAC[];
    MP_TAC (SPECL [`ds:ht_entry list`;`ht_flt_goal`] HT_TRANSLATE_BODY) THEN
    ASM_REWRITE_TAC[HT_FLT_GOAL;HT_PFLT_GOAL;HT_PLAIN_BOOL] THEN MESON_TAC[];
    MP_TAC (SPECL [`ds:ht_entry list`;`ht_flt_goal`] HT_TRANSLATE_BODY) THEN
    ASM_REWRITE_TAC[HT_FLT_GOAL;HT_PFLT_GOAL] THEN MESON_TAC[];
    FIRST_ASSUM (MP_TAC o MATCH_MP HT_XPROOF_PLAIN) THEN
    REWRITE_TAC[HT_PFLT_POLICY;ht_to_view;HT_PFLT_GOAL;set_of_list;IMAGE_CLAUSES]]);;

let HT_FLT_CHECK_PLAIN = prove
 (`!bs ds. ht_flt_check bs = SOME ds ==> ht_pflt_result (MAP ht_translate ds)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    MATCH_MP_TAC HT_PFLT_DERIVED THEN ACCEPT_TAC (CONJUNCT2 (MATCH_MP HT_FLT_CHECK_SOUND th))));;
