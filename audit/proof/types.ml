(* Functional symbol and pure type decoding. Every lookup is newest first. *)
needs "../proof/lines.ml";;

let ht_char = new_definition
 `ht_char n = ASCII (ODD(n DIV 128)) (ODD(n DIV 64)) (ODD(n DIV 32))
       (ODD(n DIV 16)) (ODD(n DIV 8)) (ODD(n DIV 4)) (ODD(n DIV 2)) (ODD n)`;;

let HT_CHAR = prove
 (`!c. ht_char(ht_ascii c) = c`,
  MATCH_MP_TAC char_INDUCT THEN
  REWRITE_TAC[FORALL_BOOL_THM] THEN REWRITE_TAC[ht_char;ht_ascii] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let HT_TEXT = prove
 (`!s. MAP ht_char (ht_text s) = s`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_text;MAP;HT_CHAR] THEN
  ASM_MESON_TAC[ht_text]);;

let ht_symbol = new_definition
 `ht_symbol xs =
    let s = MAP ht_char xs in
    if ~(s = "") /\ ht_text s = xs then SOME s else NONE`;;

let HT_SYMBOL = prove
 (`!xs s. ht_symbol xs = SOME s <=> ~(s = "") /\ xs = ht_text s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_symbol;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT;option_INJ] THEN
  ASM_MESON_TAC[HT_TEXT]);;


let ht_read_pair = new_definition
 `ht_read_pair n xs =
     ht_bind (ht_read_index n xs)
       (\p. ht_bind (ht_read_index n (SND p)) (\q. SOME(FST p,FST q,SND q)))`;;

let HT_READ_PAIR = prove
 (`!n xs i j ys. ht_read_pair n xs = SOME(i,j,ys) <=> ht_indices n [i;j] xs ys`,
  REWRITE_TAC[ht_read_pair;HT_BIND;EXISTS_PAIR_THM;HT_READ_INDEX;
              option_INJ;PAIR_EQ;ht_indices] THEN MESON_TAC[]);;

let ht_read_fun = new_definition
 `ht_read_fun tys xs =
   ht_bind (ht_read_mag xs)
    (\p. if FST p = 2 then
      ht_bind (ht_read_pair (LENGTH tys) (SND p))
       (\q. if SND(SND q) = ht_text "fun"
            then SOME(Fun (EL (FST q) tys) (EL (FST(SND q)) tys))
            else NONE)
     else NONE)`;;

let HT_OPTION_GUARD = prove
 (`!b r x. (if b then r else NONE) = SOME x <=> b /\ r = SOME x`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]);;

let HT_READ_FUN = prove
 (`!tys xs ty. ht_read_fun tys xs = SOME ty <=>
    ?args i j. ht_magnitude xs 2 args /\
      ht_indices (LENGTH tys) [i;j] args (ht_text "fun") /\
      ty = Fun (EL i tys) (EL j tys)`,
  REWRITE_TAC[ht_read_fun;HT_BIND;HT_OPTION_GUARD;EXISTS_PAIR_THM;
              HT_READ_PAIR;HT_READ_MAG;option_INJ] THEN MESON_TAC[]);;

let ht_read_tyline = new_definition
 `ht_read_tyline tys line =
   if line = ht_text "b0bool" then SOME Bool
   else if line = ht_text "b0ind" then SOME Ind
   else if line = [] then NONE
   else if HD line = 97 then ht_bind (ht_symbol (TL line)) (\s. SOME(Tyvar s))
   else if HD line = 98 then ht_read_fun tys (TL line)
   else NONE`;;

let HT_TY_BASE = prove
 (`!tys ty.
    (ht_tyline tys (ht_text "b0bool") ty <=> ty = Bool) /\
    (ht_tyline tys (ht_text "b0ind") ty <=> ty = Ind)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_tyline;ht_text;ht_ascii;MAP] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[CONS_11;RIGHT_EXISTS_AND_THM;UNWIND_THM1;UNWIND_THM2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ht_magnitude;ht_scan;ht_digit;ht_value;HD;TL;PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV);;


let HT_READ_TYLINE = prove
 (`!tys line ty. ht_read_tyline tys line = SOME ty <=> ht_tyline tys line ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_read_tyline] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[HT_TY_BASE;option_INJ] THEN MESON_TAC[];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[HT_TY_BASE;option_INJ] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ht_tyline] THEN
  STRUCT_CASES_TAC(ISPEC `line:num list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL;option_DISTINCT;HD;TL;CONS_11;HT_OPTION_GUARD] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[HT_BIND;HT_SYMBOL;option_INJ;HT_READ_FUN;ARITH_EQ] THEN
  REWRITE_TAC[HT_OPTION_GUARD;HT_READ_FUN] THEN MESON_TAC[]);;

let HT_TYPE_CASES = prove
 (`ht_read_tyline [] [98;48;98;111;111;108] = SOME Bool /\
   ht_read_tyline [Bool] [98;50;33;33;102;117;110] = SOME(Fun Bool Bool) /\
   ht_read_tyline [] [98;50;33;33;102;117;110] = NONE /\
   ht_read_tyline [Bool] [98;50;33;64;102;117;110] = NONE /\
   ht_read_tyline [Bool] [98;51;33;33;102;117;110] = NONE /\
   ht_read_tyline [Bool] [98;50;33;33;102;117;110;32] = NONE /\
   ht_read_tyline [] [97] = NONE`,
  REPLICATE_TAC 8
   (REWRITE_TAC[ht_read_tyline;ht_read_fun;ht_read_pair;ht_symbol;ht_text;
     ht_ascii;ht_read_index;ht_short;ht_read_mag;ht_scan;ht_digit;ht_value;
     MAP;CONS_11;HD;TL;LENGTH;NOT_CONS_NIL;LET_DEF;LET_END_DEF;ht_skip;
     ht_bind;ht_adjust;EL] THEN CONV_TAC NUM_REDUCE_CONV));;
