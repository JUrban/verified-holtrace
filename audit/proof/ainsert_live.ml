(* The operator directory and companion table grow in lockstep. The
   count includes ind. D indexes just the subset rows of the companion. *)
needs "../../proof/ainsert_rows.ml";;

let ht_aw_live = new_definition
 `ht_aw_live ctx ds tms prior rs p q pin pins mark limit s <=>
    ht_ck_tables ctx ds prior rs p mark pin pins s /\
    read (memory :> bytes64 (word_add ctx (word 480))) s = q /\
    read (memory :> bytes64 (word_add ctx (word 488))) s = word limit /\
    ht_bij_store rs prior tms q (FILTER ht_subset_entry ds) s`;;

let ht_aw_grows = new_definition
 `ht_aw_grows rs more p q a len <=>
    !ws. ALLPAIRS nonoverlapping rs ws /\
         ALLPAIRS nonoverlapping [(p:int64,32);(q:int64,64);(a:int64,len)] ws ==>
         ALLPAIRS nonoverlapping more ws`;;

let HT_AW_GROWS = prove
 (`!rs p q a b c xs ys zs len.
    (!ws. ALL (nonoverlapping (a,len)) ws ==> ALLPAIRS nonoverlapping (ht_aw_names a b c xs ys zs) ws)
    ==> ht_aw_grows rs (ht_aw_more rs p q a b c xs ys zs) p q a len`,
  REWRITE_TAC[ht_aw_grows;ht_aw_more;ht_aw_names;ALLPAIRS;APPEND] THEN SIMP_TAC[]);;

let ht_aw_clear = new_definition
 `ht_aw_clear ctx p q rs pin pins a len <=>
    ALLPAIRS nonoverlapping rs (ht_aw_writes ctx p q) /\
    ht_pins_clear pin pins (ht_aw_writes ctx p q) /\
    ALL (nonoverlapping (a,len)) (ht_aw_writes ctx p q) /\
    ALL (nonoverlapping (word_add ctx (word 472),8)) (ht_aw_writes ctx p q)`;;

let HT_AW_STILL = prove
 (`!ctx ds tms prior rs p q pin f g rest mark limit s t a len.
    ht_aw_live ctx ds tms prior rs (word_add p (word 32)) (word_add q (word 64))
      pin (CONS f (CONS g rest)) mark limit s /\
    ht_aw_clear ctx p q rs pin (CONS f (CONS g rest)) a len /\
    ht_aw_frame ctx p q s t ==>
    read (memory :> bytes64 (word_add ctx (word 472))) t = word mark /\
    prior mark Ind /\ ht_pins (word_add pin (word 96)) rest t /\
    ht_catalog rs prior (word_add p (word 32)) (ht_operators ds) t /\
    ht_bij_store rs prior tms (word_add q (word 64)) (FILTER ht_subset_entry ds) t`,
  REWRITE_TAC[ht_aw_live;ht_ck_tables;ht_b_directory;ht_aw_clear;ht_aw_frame] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_AT_WORD;
    MATCH_MP_TAC HT_AW_PINS THEN
    (let row = `f:(int64#byte list)#(int64#int16 list)#int64#int16 list` in
    MAP_EVERY EXISTS_TAC [row;mk_var("g",type_of row)] THEN MATCH_MP_TAC HT_PINS_KEEP);
    MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `rs:(int64#num)list`;
    MATCH_MP_TAC HT_FRAME THEN EXISTS_TAC `rs:(int64#num)list`] THEN
  MAP_EVERY EXISTS_TAC [`ht_aw_writes ctx p q`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_CATALOG_FOOTPRINT;HT_BIJ_FOOTPRINT]);;

let HT_AW_CURSORS = prove
 (`!ctx ds tms prior rs p q pin f g rest mark limit s.
    ht_aw_live ctx ds tms prior rs p q pin (CONS f (CONS g rest)) mark limit s ==>
    ht_aw_cursors ctx p q pin (LENGTH(ht_operators ds)) limit (2+LENGTH rest) s`,
  REWRITE_TAC[ht_aw_live;ht_ck_tables;ht_b_directory;ht_aw_cursors;LENGTH;
    ARITH_RULE `SUC(SUC n) = 2+n`] THEN SIMP_TAC[]);;

let HT_AW_NEW = prove
 (`!ctx ds tms types more p q pin rest mark limit n k absn repn vs pred s.
    let es = CONS (HSubset n k absn repn vs pred) ds in
    read (memory :> bytes64 (word_add ctx (word 472))) s = word mark /\
    types mark Ind /\ ht_pins (word_add pin (word 96)) rest s /\
    ht_aw_cursors ctx p q (word_add pin (word 96)) (SUC(LENGTH(ht_operators ds))) limit (LENGTH rest) s /\
    ht_catalog more types p (ht_operators es) s /\
    ht_bij_store more types tms q (FILTER ht_subset_entry es) s ==>
    ht_aw_live ctx es tms types more p q (word_add pin (word 96)) rest mark limit s`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;ht_aw_cursors;ht_aw_live;ht_ck_tables;
    ht_b_directory;ht_operators;ht_tyops;APPEND;LENGTH] THEN SIMP_TAC[]);;
