(* Refine the fixed byte grammar to the general parser with the very same
   resolved instruction history as the proof of HT_MACHINE. *)
needs "../../proof/slice.ml";;
needs "../../proof/combined.ml";;
load_path := !load_path @ [".."];;
needs "../../proof/native.ml";;

let ht_types = new_definition
 `ht_types = [Fun Bool (Fun Bool Bool);Fun Bool Bool;Bool]`;;
let ht_terms = new_definition
 `ht_terms = REVERSE ht_env`;;

let ht_slice_decls = new_definition
 `ht_slice_decls = [[98;48;98;111;111;108];[98;50;33;33;102;117;110];
              [98;50;64;33;102;117;110];[99;33;61];[100;35;112];
              [101;64;64;33];[101;35;33;64];[102;64;35;35];
              [101;35;33;36];[101;64;94;33];[101;35;33;94]]`;;

let HT_SHORT_CONS = prove
 (`!n c t i. ht_short c = i + 1 /\ i < n /\ n < 2 EXP 64
             ==> ht_index n (CONS c t) i t`,
  SIMP_TAC[ht_index;NOT_CONS_NIL;HD;TL]);;

let HT_INDEX_TAC =
  MATCH_MP_TAC HT_SHORT_CONS THEN REWRITE_TAC[ht_short;LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;;

let rec HT_IDS_TAC count =
  if count = 0 then REWRITE_TAC[ht_indices] else
  ONCE_REWRITE_TAC[ht_indices] THEN
  W(fun (_,w) ->
    (* Take the tail of the actual input in the index goal. *)
    let first = lhand(body(rand w)) in
    let rest = rand(rand(rator(rator first))) in
    EXISTS_TAC rest) THEN
  CONJ_TAC THENL [HT_INDEX_TAC;HT_IDS_TAC(count-1)];;

let HT_TY_TAC ty proof =
  ONCE_REWRITE_TAC[ht_parse] THEN DISJ1_TAC THEN EXISTS_TAC ty THEN
  CONJ_TAC THENL [REWRITE_TAC[ht_tyline] THEN proof;ALL_TAC];;

let HT_FUN_TAC i args =
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [mk_cons `50` args;args;mk_small_numeral i;`0`] THEN
  REPEAT CONJ_TAC THENL
   [REFL_TAC;
    REWRITE_TAC[ht_magnitude;NOT_CONS_NIL;HD;ht_digit] THEN CONV_TAC NUM_REDUCE_CONV THEN
    EXISTS_TAC args THEN
    REWRITE_TAC[ht_scan;ht_digit;ht_value;HD;TL;NOT_CONS_NIL] THEN
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[ht_text;ht_ascii;MAP] THEN CONV_TAC NUM_REDUCE_CONV THEN
    HT_IDS_TAC 2;
    REWRITE_TAC[ONE;EL;HD;TL]];;


let HT_TM_TYPED = prove
 (`!tm ty. welltyped tm /\ typeof tm = ty ==> tm has_type ty`,
  MESON_TAC[WELLTYPED]);;

let HT_TM_TAC tm tag args k rest proof =
  ONCE_REWRITE_TAC[ht_parse] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  EXISTS_TAC tm THEN CONJ_TAC THENL
   [REWRITE_TAC[ht_tmline] THEN
    MAP_EVERY EXISTS_TAC [mk_small_numeral tag;args;mk_small_numeral k;rest] THEN
    REPEAT CONJ_TAC THENL
     [REFL_TAC; HT_INDEX_TAC;
      MATCH_MP_TAC HT_TM_TYPED THEN
      REWRITE_TAC[ONE;TWO;EL;HD;TL;ht_eq;ht_p;ht_redex;ht_goal;equation;
                  WELLTYPED_CLAUSES;typeof;codomain;type_INJ] THEN MESON_TAC[];
      proof];
    ALL_TAC];;

let HT_APP_TAC tm tag args k rest i j =
  HT_TM_TAC tm tag args k rest
   (DISJ2_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [mk_small_numeral i;mk_small_numeral j] THEN
    CONJ_TAC THENL [HT_IDS_TAC 2;ALL_TAC] THEN
    (if tag = 101 then DISJ1_TAC
     else DISJ2_TAC THEN CONJ_TAC THENL [REFL_TAC;ALL_TAC] THEN
       MAP_EVERY EXISTS_TAC [`"p"`;`Bool`]) THEN
    REWRITE_TAC[ARITH_RULE `5 = SUC 4`;ARITH_RULE `4 = SUC 3`;ARITH_RULE `3 = SUC 2`;
                TWO;ONE;EL;HD;TL;ht_redex;ht_p;ht_goal;ht_eq;equation;typeof;codomain]);;

let HT_DECLARATIONS = prove
 (`!lines ins. ht_parse lines ht_types ht_terms 0 [] NONE ins ==>
    ht_parse (APPEND ht_slice_decls lines) [] [] 0 [] NONE ins`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_types;ht_terms;REVERSE;ht_env;ht_slice_decls;APPEND] THEN
  DISCH_TAC THEN
  HT_TY_TAC `Bool` (DISJ2_TAC THEN DISJ1_TAC THEN
    REWRITE_TAC[ht_text;ht_ascii;MAP] THEN CONV_TAC NUM_REDUCE_CONV) THEN
  HT_TY_TAC `Fun Bool Bool` (HT_FUN_TAC 0 `[33;33;102;117;110]`) THEN
  HT_TY_TAC `Fun Bool (Fun Bool Bool)` (HT_FUN_TAC 1 `[64;33;102;117;110]`) THEN
  HT_TM_TAC `Equal Bool` 99 `[33;61]` 0 `[61]`
   (DISJ1_TAC THEN CONJ_TAC THENL [REFL_TAC; DISJ1_TAC THEN
    CONJ_TAC THENL [REFL_TAC;EXISTS_TAC `Bool` THEN REFL_TAC]]) THEN
  HT_TM_TAC `ht_p` 100 `[35;112]` 2 `[112]`
   (DISJ2_TAC THEN DISJ1_TAC THEN CONJ_TAC THENL [REFL_TAC;ALL_TAC] THEN
    EXISTS_TAC `"p"` THEN REWRITE_TAC[ht_p;TWO;ONE;EL;HD;TL;NOT_CONS_NIL;
          ht_text;ht_ascii;MAP] THEN CONV_TAC NUM_REDUCE_CONV) THEN
  HT_APP_TAC `Comb (Equal Bool) ht_p` 101 `[64;64;33]` 1 `[64;33]` 1 0 THEN
  HT_APP_TAC `ht_eq` 101 `[35;33;64]` 2 `[33;64]` 0 1 THEN
  HT_APP_TAC `Abs "p" Bool ht_p` 102 `[64;35;35]` 1 `[35;35]` 2 2 THEN
  HT_APP_TAC `ht_redex` 101 `[35;33;36]` 2 `[33;36]` 0 3 THEN
  HT_APP_TAC `Comb (Equal Bool) ht_redex` 101 `[64;94;33]` 1 `[94;33]` 5 0 THEN
  HT_APP_TAC `ht_goal` 101 `[35;33;94]` 2 `[33;94]` 0 5 THEN
  ASM_REWRITE_TAC[]);;

let ht_rest = new_definition
 `ht_rest n ins bs <=>
   ?lines. MAP val (bs:byte list) =
             ITLIST (\l acc. APPEND l (CONS 10 acc)) lines [] /\
           ALL (ALL (\c. 32 <= c /\ c <= 126)) lines /\
           ht_parse lines ht_types ht_terms n [] NONE ins`;;

let HT_PREPEND_RECORD = prove
 (`!line claim n r h p ins raw bs.
    MAP val raw = APPEND line (CONS 10 (APPEND claim [10])) /\
    ALL (\c. 32 <= c /\ c <= 126) line /\
    ALL (\c. 32 <= c /\ c <= 126) claim /\
    ht_inference ht_types ht_terms n line r /\
    ht_claim ht_terms claim h p /\
    ht_rest (SUC n) ins bs
    ==> ht_rest n (CONS (r,h,p) ins) (APPEND raw bs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_rest] THEN STRIP_TAC THEN
  EXISTS_TAC `CONS (line:num list) (CONS claim (lines:(num list)list))` THEN
  ASM_REWRITE_TAC[MAP_APPEND;ITLIST;ALL;GSYM APPEND_ASSOC;APPEND] THEN
  ONCE_REWRITE_TAC[ht_parse] THEN REPLICATE_TAC 2 DISJ2_TAC THEN DISJ1_TAC THEN
  EXISTS_TAC `r:ht_rule` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[ht_parse] THEN REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`r:ht_rule`;`h:term list`;`p:term`;`ins:(ht_rule#term list#term)list`] THEN
  ASM_REWRITE_TAC[]);;

let HT_EL_TAC =
  REWRITE_TAC[ht_terms;REVERSE;ht_env;APPEND;ARITH_RULE `6 = SUC 5`;
              ARITH_RULE `5 = SUC 4`;ARITH_RULE `4 = SUC 3`;ARITH_RULE `3 = SUC 2`;
              TWO;ONE;EL;HD;TL];;

let HT_PREPEND_TAC th line claim ids j =
  MATCH_MP_TAC(SPECL [line;claim] HT_PREPEND_RECORD) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[th;MAP;APPEND] THEN CONV_TAC WORD_REDUCE_CONV;
    REWRITE_TAC[ALL] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[ALL] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[ht_inference] THEN MAP_EVERY EXISTS_TAC [lhand line;rand line] THEN
    CONJ_TAC THENL [REFL_TAC;ALL_TAC] THEN
    (if length ids = 1 then DISJ1_TAC else DISJ2_TAC THEN DISJ1_TAC) THEN
    MAP_EVERY EXISTS_TAC (map mk_small_numeral ids) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ht_terms;REVERSE;ht_env;APPEND] THEN HT_IDS_TAC(length ids);
      HT_EL_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    REWRITE_TAC[ht_claim] THEN
    MAP_EVERY EXISTS_TAC [j;rand claim] THEN REPEAT CONJ_TAC THENL
     [REFL_TAC;
      REWRITE_TAC[ht_terms;REVERSE;ht_env;APPEND] THEN HT_IDS_TAC(length(dest_list j));
      REWRITE_TAC[MAP;APPEND] THEN HT_EL_TAC];
    ASM_REWRITE_TAC[]];;

let HT_WIRE = prove
 (`!db raw r h p ins bs. LENGTH db < 2 EXP 64 /\ ht_line raw (r,h,p) /\
     ht_step r db h p /\ ht_rest (SUC (LENGTH db)) ins bs
     ==> ht_rest (LENGTH db) (CONS (r,h,p) ins) (APPEND raw bs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_line;PAIR_EQ] THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[ht_step;ht_get] THEN REPEAT STRIP_TAC THENL
   [HT_PREPEND_TAC ht_u `[85;38]` `[116;38;38]` [6] `[6;6]`;
    HT_PREPEND_TAC ht_z `[90;33;33]` `[116;37]` [0;0] `[4]`;
    HT_PREPEND_TAC ht_r `[82;38]` `[116;37]` [6] `[4]`;
    HT_PREPEND_TAC ht_v `[86;33;33]` `[116;37]` [0;0] `[4]`;
    HT_PREPEND_TAC ht_b `[66;35]` `[116;33]` [2] `[0]`;
    HT_PREPEND_TAC ht_finish `[86;33;64]` `[116;33]` [0;1] `[0]`]);;

let HT_REST = prove
 (`!ins bs db. ht_decode ins bs /\ ht_run ins db ([],ht_goal) /\
               LENGTH db + LENGTH bs < 2 EXP 64
               ==> ht_rest (LENGTH db) ins bs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_decode;ht_rest] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `[]:(num list)list` THEN ASM_REWRITE_TAC[MAP;ITLIST;ALL;ht_parse];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_decode;ht_run] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun th -> if lhs(concl th) = `bs:byte list` then SUBST1_TAC th else failwith "bytes") THEN
  SUBGOAL_THEN `0 < LENGTH(raw:byte list)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ht_line]) THEN
    REWRITE_TAC[ht_u;ht_z;ht_r;ht_v;ht_b;ht_finish] THEN
    MESON_TAC[LENGTH;LT_0]; ALL_TAC] THEN
  UNDISCH_TAC `LENGTH(db:(term list#term)list) + LENGTH(bs:byte list) < 2 EXP 64` THEN
  ASM_REWRITE_TAC[LENGTH_APPEND] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[PAIR] (SPECL
    [`db:(term list#term)list`;`raw:byte list`;`FST(h:ht_rule#term list#term)`;
     `FST(SND(h:ht_rule#term list#term))`;`SND(SND(h:ht_rule#term list#term))`]
    HT_WIRE)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL
     [`rest:byte list`;`CONS (SND(h:ht_rule#term list#term)) db`]) THEN
  ASM_REWRITE_TAC[LENGTH] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let HT_GENERAL = prove
 (`!bs. LENGTH bs < 2 EXP 64 /\
        (?rest ins. bs = APPEND ht_header rest /\ ht_decode ins rest /\
                    ht_run ins [] ([],ht_goal)) ==>
        ht_pure (MAP val bs) [] ht_goal`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ins:(ht_rule#term list#term)list`;`rest:byte list`;
                `[]:(term list#term)list`] HT_REST) THEN
  ASM_REWRITE_TAC[LENGTH;ADD_CLAUSES;ht_rest] THEN ANTS_TAC THENL
   [UNDISCH_TAC `LENGTH(bs:byte list) < 2 EXP 64` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;
    STRIP_TAC] THEN
  REWRITE_TAC[ht_pure] THEN MAP_EVERY EXISTS_TAC
   [`APPEND ht_slice_decls lines`;`ins:(ht_rule#term list#term)list`] THEN
  ASM_SIMP_TAC[MAP_APPEND;HT_DECLARATIONS;ALL_APPEND] THEN
  REWRITE_TAC[ht_octets;ht_header;ht_slice_decls;APPEND;ITLIST;ht_text;ht_ascii;MAP;ALL] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_MACHINE_NATIVE = prove
 (`!bs a tbl pc stackpointer returnaddress. LENGTH bs < 2 EXP 64 ==>
    ensures x86
      (\s. bytes_loaded s (word pc) ht_walk_mc /\
           read RIP s = word pc /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word 2] s /\
           ht_input s a bs /\ ht_table tbl ht_next s)
      (\s. read RIP s = returnaddress /\
           read RSP s = word_add stackpointer (word 8) /\
           (C_RETURN s = word 1 ==>
             ht_pure (MAP val bs) [] ht_goal /\
             ([] |- ht_goal) /\ ([] |= ht_goal)))
      (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`,
  REPEAT STRIP_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s. read RIP s = returnaddress /\
         read RSP s = word_add stackpointer (word 8) /\
         (C_RETURN s = word 1 ==>
          (?rest ins. bs = APPEND ht_header rest /\ ht_decode ins rest /\
                      ht_run ins [] ([],ht_goal)) /\ ([] |- ht_goal) /\ ([] |= ht_goal))` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o check(is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_GENERAL];
    MATCH_MP_TAC HT_MACHINE_SEMANTIC THEN ASM_REWRITE_TAC[]]);;
