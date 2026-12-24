(* A byte language inside HOLTrace 1. Each edge below consumes a complete
   native instruction and its checked t line, or the initial declarations. *)
needs "../../proof/kernel.ml";;
needs "../../proof/walk.ml";;

let ht_p = new_definition `ht_p = Var "p" Bool`;;
let ht_redex = new_definition `ht_redex = Comb (Abs "p" Bool ht_p) ht_p`;;
let ht_goal = new_definition `ht_goal = (ht_redex === ht_p)`;;
let ht_eq = new_definition `ht_eq = (ht_p === ht_p)`;;

(* The fixed environment is in declaration order. The three types are
   Bool, Bool -> Bool, Bool -> Bool -> Bool. *)
let ht_env = new_definition
 `ht_env = [Equal Bool; ht_p; Comb (Equal Bool) ht_p; ht_eq;
            Abs "p" Bool ht_p; ht_redex; Comb (Equal Bool) ht_redex; ht_goal]`;;

let HT_ENV_OK = prove
 (`ALL welltyped ht_env`,
  REWRITE_TAC[ht_env; ht_goal; ht_redex; ht_eq; ht_p; ALL; equation;
              WELLTYPED_CLAUSES; typeof; codomain; type_INJ; type_DISTINCT] THEN
  MESON_TAC[]);;

let ht_byte n = mk_comb(`word:num->byte`,mk_small_numeral n);;
let ht_literal str =
  mk_list (List.init (String.length str) (fun i -> ht_byte (Char.code str.[i])),
           `:byte`);;
let ht_string_def name str =
  new_definition(mk_eq(mk_var(name,`:byte list`),ht_literal str));;

let ht_header = ht_string_def "ht_header"
  "HOLTrace 1\nb0bool\nb2!!fun\nb2@!fun\nc!=\nd#p\ne@@!\ne#!@\nf@##\ne#!$\ne@^!\ne#!^\n";;
let ht_u = ht_string_def "ht_u" "U&\nt&&\n";;
let ht_z = ht_string_def "ht_z" "Z!!\nt%\n";;
let ht_r = ht_string_def "ht_r" "R&\nt%\n";;
let ht_v = ht_string_def "ht_v" "V!!\nt%\n";;
let ht_b = ht_string_def "ht_b" "B#\nt!\n";;
let ht_finish = ht_string_def "ht_finish" "V!@\nt!\n";;

(* State 0 traps, 1 accepts. 2 starts, 3 has only the declarations,
   4 has [p] |- p, 5 has |- p=p, 6 has |- redex=p above |- p=p.
   The compiler and its state allocations are outside the kernel. *)
let ht_edges =
  [2,ht_header,3; 3,ht_u,4; 3,ht_r,5; 4,ht_z,5;
   5,ht_v,5; 5,ht_b,6; 6,ht_finish,1];;

let ht_octet tm = dest_small_numeral(rand tm);;
let ht_rows =
  let rows = Array.make 256 [] and next = ref 7 in
  let rec add q dest = function
    [] -> failwith "empty edge"
  | b::bs ->
    let r = if bs = [] then dest else (incr next; !next - 1) in
    let c = ht_octet b in
    if can (assoc c) rows.(q) then failwith "nondeterministic edge";
    rows.(q) <- (c,r)::rows.(q);
    if bs <> [] then add r dest bs in
  do_list (fun (q,th,r) -> add q r (dest_list(rand(concl th)))) ht_edges;
  rows;;

let ht_row_term q b =
  itlist (fun (c,r) z -> mk_cond(mk_eq(b,ht_byte c),ht_byte r,z))
         ht_rows.(q) (ht_byte 0);;

let ht_next =
  let q = `q:byte` and b = `b:byte` in
  let body = itlist (fun n z -> if ht_rows.(n) = [] then z else
      mk_cond(mk_eq(q,ht_byte n),ht_row_term n b,z)) (0--255) (ht_byte 0) in
  new_definition(mk_eq(list_mk_comb(`ht_next:byte->byte->byte`,[q;b]),body));;

let ht_pass = new_definition
 `ht_pass q bs <=> ht_walk ht_next q bs = word 1`;;

(* Row reductions also certify that every entry, including every absent
   transition, has its specified value. *)
let ht_row_rule n =
  let b = `b:byte` in
  let lhs = list_mk_comb(`ht_next`,[ht_byte n;b]) in
  prove(mk_forall(b,mk_eq(lhs,ht_row_term n b)),
        GEN_TAC THEN REWRITE_TAC[ht_next] THEN CONV_TAC WORD_REDUCE_CONV);;
let ht_row_thms = Array.init 256 ht_row_rule;;

let HT_DEAD = prove
 (`!bs. ~ht_pass (word 0) bs`,
  REWRITE_TAC[ht_pass] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ht_walk;ht_row_thms.(0)] THEN CONV_TAC WORD_REDUCE_CONV);;

let HT_END = prove
 (`!bs. ht_pass (word 1) bs <=> bs = []`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_pass; ht_walk; ht_row_thms.(1); NOT_CONS_NIL;
              REWRITE_RULE[ht_pass] HT_DEAD]);;

let ht_prefix = new_definition
 `ht_prefix cs q bs <=> ?t. bs = APPEND cs t /\ ht_pass q t`;;

let HT_SINGLE = prove
 (`!q c r. ~(q = word 1) /\
      (!b. ht_next q b = if b = c then r else word 0)
     ==> !bs. ht_pass q bs <=> ht_prefix [c] r bs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ht_prefix; APPEND; NOT_CONS_NIL; CONS_11;
                  ht_pass; ht_walk; GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1; UNWIND_THM2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[REWRITE_RULE[ht_pass] HT_DEAD]);;

let HT_BRANCH = prove
 (`!q c r e u. ~(q = word 1) /\ ~(c = e) /\
      (!b. ht_next q b = if b = c then r else if b = e then u else word 0)
     ==> !bs. ht_pass q bs <=> ht_prefix [c] r bs \/ ht_prefix [e] u bs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ht_prefix; APPEND; NOT_CONS_NIL; CONS_11;
                  ht_pass; ht_walk; GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1; UNWIND_THM2] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[REWRITE_RULE[ht_pass] HT_DEAD] THEN
  ASM_MESON_TAC[]);;

let HT_JOIN = prove
 (`!r cs u. (!t. ht_pass r t <=> ht_prefix cs u t) ==>
           !bs c. ht_prefix [c] r bs <=> ht_prefix (CONS c cs) u bs`,
  REWRITE_TAC[ht_prefix; APPEND] THEN MESON_TAC[]);;

(* Compose the one-byte lemmas up to the next instruction boundary. *)
let ht_instruction q =
  let rec follow i =
    let row = ht_rows.(i) in
    let lemma = if length row = 1 then HT_SINGLE else HT_BRANCH in
    let specialized = SPECL (map ht_byte (i::flat(map (fun (c,r)->[c;r]) row))) lemma in
    let rule = MP specialized
       (prove(lhand(concl specialized),
              REWRITE_TAC[ht_row_thms.(i)] THEN CONV_TAC WORD_REDUCE_CONV)) in
    let extend (_,r) = MATCH_MP HT_JOIN (follow r) in
    REWRITE_RULE (map extend (filter (fun (_,r) -> r >= 7) row)) rule in
  REWRITE_RULE (map (fun (_,th,_) -> SYM th) ht_edges) (follow q);;

let HT_HEADER = ht_instruction 2;;
let HT_START = ht_instruction 3;;
let HT_Z = ht_instruction 4;;
let HT_EQ = ht_instruction 5;;
let HT_FINAL = ht_instruction 6;;

(* Decoding relates actual records to the resolved input of ht_run.
   & # % ! refer to term 1,5,3,7 respectively in the eight-term arena.
   ! and @ on theorem operands are distances 0 and 1 from the last t. *)
let ht_line = new_definition
 `ht_line raw ins <=>
    raw = ht_u /\ ins = (HAssume ht_p,[ht_p],ht_p) \/
    raw = ht_z /\ ins = (HDeduct 0 0,[],ht_eq) \/
    raw = ht_r /\ ins = (HRefl ht_p,[],ht_eq) \/
    raw = ht_v /\ ins = (HTrans 0 0,[],ht_eq) \/
    raw = ht_b /\ ins = (HBeta ht_redex,[],ht_goal) \/
    raw = ht_finish /\ ins = (HTrans 0 1,[],ht_goal)`;;

let ht_decode = new_recursive_definition list_RECURSION
 `(ht_decode [] bs <=> bs = []) /\
  (ht_decode (CONS i ins) bs <=>
    ?raw rest. bs = APPEND raw rest /\ ht_line raw i /\ ht_decode ins rest)`;;

let ht_exact = new_definition
 `ht_exact bs db <=>
    ?ins. ht_decode ins bs /\ ht_run ins db ([],ht_goal)`;;

let HT_TAKE = prove
 (`!raw r h p db bs.
      ht_line raw (r,h,p) /\ ht_step r db h p /\ ht_exact bs (CONS (h,p) db)
      ==> ht_exact (APPEND raw bs) db`,
  REWRITE_TAC[ht_exact] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `CONS (r,h,p) (ins:(ht_rule#term list#term)list)` THEN
  ASM_REWRITE_TAC[ht_run; ht_decode] THEN ASM_MESON_TAC[]);;

let HT_STOP = prove
 (`!db. ht_exact [] (CONS ([],ht_goal) db)`,
  GEN_TAC THEN REWRITE_TAC[ht_exact] THEN
  EXISTS_TAC `[]:(ht_rule#term list#term)list` THEN
  REWRITE_TAC[ht_decode; ht_run; ht_get; LENGTH; LT_0; EL; HD]);;

let HT_REFL_STEP = prove
 (`!db. ht_step (HRefl ht_p) db [] ht_eq`,
  REWRITE_TAC[ht_step;ht_eq;ht_p;WELLTYPED_CLAUSES]);;

let HT_ASSUME_STEP = prove
 (`!db. ht_step (HAssume ht_p) db [ht_p] ht_p`,
  REWRITE_TAC[ht_step;ht_p;has_type_RULES]);;

let HT_DEDUCT_STEP = prove
 (`!db. ht_step (HDeduct 0 0) (CONS ([ht_p],ht_p) db) [] ht_eq`,
  GEN_TAC THEN REWRITE_TAC[ht_step] THEN
  MAP_EVERY EXISTS_TAC [`[ht_p]`;`[ht_p]`;`ht_p`;`ht_p`] THEN
  REWRITE_TAC[ht_eq;ht_get;LENGTH;LT_0;EL;HD;FILTER;o_THM;ACONV_REFL;TERM_UNION]);;

let HT_BETA_STEP = prove
 (`!db. ht_step (HBeta ht_redex) db [] ht_goal`,
  GEN_TAC THEN REWRITE_TAC[ht_step] THEN
  MAP_EVERY EXISTS_TAC [`"p"`;`Bool`;`ht_p`] THEN
  REWRITE_TAC[ht_goal;ht_redex;ht_p;WELLTYPED_CLAUSES]);;

let HT_TRANS_STEP = prove
 (`!db. ht_step (HTrans 0 0) (CONS ([],ht_eq) db) [] ht_eq`,
  GEN_TAC THEN REWRITE_TAC[ht_step] THEN
  MAP_EVERY EXISTS_TAC [`[]:term list`;`[]:term list`;`ht_p`;`ht_p`;`ht_p`;`ht_p`] THEN
  REWRITE_TAC[ht_get;LENGTH;LT_0;EL;HD;ht_eq;ACONV_REFL;TERM_UNION]);;

let HT_FINISH_STEP = prove
 (`!db. ht_step (HTrans 0 1) (CONS ([],ht_goal) (CONS ([],ht_eq) db)) [] ht_goal`,
  GEN_TAC THEN REWRITE_TAC[ht_step] THEN
  MAP_EVERY EXISTS_TAC [`[]:term list`;`[]:term list`;`ht_redex`;`ht_p`;`ht_p`;`ht_p`] THEN
  REWRITE_TAC[ht_get;LENGTH;ONE;LT_SUC;LT_0;EL;HD;TL;ht_goal;ht_eq;
              ACONV_REFL;TERM_UNION]);;

let HT_TAKE_TAC raw r h p step =
  MATCH_MP_TAC(SPECL [raw;r;h;p] HT_TAKE) THEN
  REWRITE_TAC[ht_line;step];;

let HT_EQ_SUFFIX = prove
 (`!n bs db. LENGTH bs < n /\ ht_pass (word 5) bs
             ==> ht_exact bs (CONS ([],ht_eq) db)`,
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[HT_EQ] THEN
  REWRITE_TAC[HT_FINAL;ht_prefix;HT_END; GSYM CONJ_ASSOC;
    MESON[] `(?x:A. P x /\ x = a) <=> P a`; APPEND_NIL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (DISJ_CASES_THEN2 SUBST1_TAC (CHOOSE_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THENL
   [DISCH_TAC THEN
    HT_TAKE_TAC `ht_b` `HBeta ht_redex` `[]:term list` `ht_goal` HT_BETA_STEP THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM APPEND_NIL] THEN
    HT_TAKE_TAC `ht_finish` `HTrans 0 1` `[]:term list` `ht_goal` HT_FINISH_STEP THEN
    REWRITE_TAC[HT_STOP];
    DISCH_TAC THEN
    HT_TAKE_TAC `ht_v` `HTrans 0 0` `[]:term list` `ht_eq` HT_TRANS_STEP THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND;ht_v;LENGTH]) THEN ASM_ARITH_TAC]);;

let HT_REPLAY = prove
 (`!bs. ht_pass (word 2) bs ==>
        ?rest. bs = APPEND ht_header rest /\ ht_exact rest []`,
  GEN_TAC THEN REWRITE_TAC[HT_HEADER;ht_prefix] THEN
  DISCH_THEN(X_CHOOSE_THEN `rest:byte list` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
  DISCH_TAC THEN EXISTS_TAC `rest:byte list` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[HT_START;ht_prefix;HT_Z]) THEN
  DISCH_THEN(DISJ_CASES_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))) THENL
   [DISCH_TAC THEN HT_TAKE_TAC `ht_r` `HRefl ht_p` `[]:term list` `ht_eq` HT_REFL_STEP;
    DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    HT_TAKE_TAC `ht_u` `HAssume ht_p` `[ht_p]` `ht_p` HT_ASSUME_STEP THEN
    HT_TAKE_TAC `ht_z` `HDeduct 0 0` `[]:term list` `ht_eq` HT_DEDUCT_STEP] THEN
  ASM_MESON_TAC[HT_EQ_SUFFIX;ARITH_RULE `!n. n < SUC n`]);;

let HT_ACCEPT = prove
 (`!bs. ht_pass (word 2) bs ==>
       (?rest ins. bs = APPEND ht_header rest /\ ht_decode ins rest /\
                   ht_run ins [] ([],ht_goal)) /\ ([] |- ht_goal)`,
  MESON_TAC[HT_REPLAY; ht_exact; HT_SOUND]);;

let HT_MACHINE = prove
 (`!bs a tbl pc stackpointer returnaddress. LENGTH bs < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_walk_mc /\
           read RIP s = word pc /\
           read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word 2] s /\
           ht_input s a bs /\ ht_table tbl ht_next s)
      (\s. read RIP s = returnaddress /\ read RSP s = word_add stackpointer (word 8) /\
           (C_RETURN s = word 1 ==>
            (?rest ins. bs = APPEND ht_header rest /\ ht_decode ins rest /\
                        ht_run ins [] ([],ht_goal)) /\ ([] |- ht_goal)))
      (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`,
  REPEAT STRIP_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = returnaddress /\ read RSP s = word_add stackpointer (word 8) /\
         C_RETURN s = word_zx (ht_walk ht_next (word 2) bs)` THEN
  CONJ_TAC THENL
   [BETA_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN MATCH_MP_TAC HT_ACCEPT THEN REWRITE_TAC[ht_pass] THEN
    FIRST_X_ASSUM (MP_TAC o AP_TERM `word_zx:int64->byte`) THEN
    SIMP_TAC[WORD_ZX_ZX;DIMINDEX_8;DIMINDEX_64;WORD_ZX_1;ARITH];
    MP_TAC(SPECL [`bs:byte list`;`a:int64`;`tbl:int64`;`ht_next`;`word 2:byte`;
                  `pc:num`;`stackpointer:int64`;`returnaddress:int64`] HT_WALK_SUBROUTINE) THEN
    ASM_REWRITE_TAC[WORD_REDUCE_CONV `word_zx(word 2:byte):int64`]]);;
