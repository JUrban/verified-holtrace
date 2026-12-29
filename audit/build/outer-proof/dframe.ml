(* The descriptor's rows reference the original input. Frame both,
   including all names that will be installed after the A record. *)
needs "../outer-proof/drows.ml";;

let HT_AGREE_PIECE = prove
 (`!rs a n i k s t. ht_agrees rs s t /\ MEM (a,n) rs /\ i+k <= n ==>
    ht_agrees [(word_add a (word i),k)] s t`,
  REWRITE_TAC[ht_agrees;MEM;PAIR_EQ] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_AGREE_PAIR = prove
 (`!x y s t. ht_agrees [x] s t /\ ht_agrees [y] s t ==> ht_agrees [x;y] s t`,
  REWRITE_TAC[ht_agrees;MEM] THEN MESON_TAC[]);;

let HT_DS_AGREE = prove
 (`!a bs zs buf names s t.
    ht_agrees [(a,LENGTH(APPEND bs (CONS (word 93:byte) zs)));
               (buf,16*SUC(LENGTH(names:string list)))] s t ==>
    ht_agrees [(a,LENGTH bs)] s t /\
    ht_same_words (buf,16*SUC(LENGTH names)) s t /\
    ht_agrees [(word_add a (word(SUC(LENGTH bs))),LENGTH zs);
               (word_add buf (word 16),16*LENGTH names)] s t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN DISCH_TAC THEN
  let piece a n i k =
    FIRST_ASSUM (fun h -> MP_TAC(SPECL [rand(rator(rator(concl h)));a;n;i;k;`s:x86state`;`t:x86state`]
       HT_AGREE_PIECE)) THEN
    ASM_REWRITE_TAC[MEM;WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC in
  REPEAT CONJ_TAC THENL
   [piece `a:int64` `LENGTH(bs:byte list) + SUC(LENGTH(zs:byte list))` `0` `LENGTH(bs:byte list)`;
    MATCH_MP_TAC HT_AGREE_WORDS THEN FIRST_ASSUM (fun h ->
      EXISTS_TAC (rand(rator(rator(concl h))))) THEN ASM_REWRITE_TAC[MEM];
    MATCH_MP_TAC HT_AGREE_PAIR THEN CONJ_TAC THENL
     [piece `a:int64` `LENGTH(bs:byte list) + SUC(LENGTH(zs:byte list))`
        `SUC(LENGTH(bs:byte list))` `LENGTH(zs:byte list)`;
      piece `buf:int64` `16*SUC(LENGTH(names:string list))` `16` `16*LENGTH(names:string list)`]]);;

let HT_DS_ROWS_FOOTPRINT = prove
 (`!names a xs buf. ht_footprint [(a,LENGTH xs);(buf,16*LENGTH names)]
                                  (ht_ds_rows a xs names buf)`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ht_footprint;ht_ds_rows;LENGTH] THEN
  CONJ_TAC THENL [MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `(xs:byte list) = APPEND bs (CONS (word 93) zs)` SUBST_ALL_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_DS_AGREE) THEN
  FIRST_ASSUM (fun h -> let th = GEN_REWRITE_RULE I [ht_same_words] h in
    MAP_EVERY (MP_TAC o C SPEC th) [`0`;`8`]) THEN
  REWRITE_TAC[WORD_ADD_0;ARITH_RULE `8+8 <= 16*SUC n`;ARITH_RULE `0+8 <= 16*SUC n`] THEN
  REPEAT DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`bs:byte list`;`zs:byte list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_AGREE_INPUT THEN MAP_EVERY EXISTS_TAC
     [`[(a:int64,LENGTH(bs:byte list))]`;`s:x86state`] THEN ASM_REWRITE_TAC[MEM];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[]]);;
