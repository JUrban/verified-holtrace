(* Deterministic reference parser on lists of complete records. *)
needs "../proof/inference.ml";;

let ht_kind = new_definition
 `ht_kind line =
   if HD line = 97 \/ HD line = 98 then 1
   else if HD line = 99 \/ HD line = 100 \/ HD line = 101 \/ HD line = 102 then 2
   else if HD line = 116 then 3
   else if HD line = 47 then 4
   else 0`;;

let HT_TYPE_KIND = prove
 (`!tys line ty. ht_tyline tys line ty ==> ht_kind line = 1`,
  REWRITE_TAC[ht_tyline] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_kind;HD;ht_text;MAP;ht_ascii] THEN CONV_TAC NUM_REDUCE_CONV);;

let HT_TERM_KIND = prove
 (`!tys tms line tm. ht_tmline tys tms line tm ==> ht_kind line = 2`,
  REWRITE_TAC[ht_tmline] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_kind;HD;ARITH_EQ]);;

let HT_INFERENCE_KIND = prove
 (`!tys tms n line r. ht_inference tys tms n line r ==> ht_kind line = 0`,
  REWRITE_TAC[ht_inference] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_kind;HD;ARITH_EQ]);;

let HT_CLAIM_KIND = prove
 (`!tms line h p. ht_claim tms line h p ==> ht_kind line = 3`,
  REWRITE_TAC[ht_claim] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_kind;HD;ARITH_EQ]);;

let ht_read_name = new_recursive_definition list_RECURSION
 `(ht_read_name n names [] = NONE) /\
  (ht_read_name n names (CONS tag args) =
     if tag = 47 then
       ht_bind (ht_read_index n args)
        (\q. if ~(SND q = []) /\ ~(MEM (SND q) names) then SOME(SND q) else NONE)
     else NONE)`;;

let HT_READ_NAME = prove
 (`!n names line name. ht_read_name n names line = SOME name <=>
    ?args i. line = CONS 47 args /\ ht_index n args i name /\
         ~(name = []) /\ ~(MEM name names)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ht_read_name;HT_OPTION_GUARD;HT_BIND;HT_READ_INDEX;EXISTS_PAIR_THM;
    option_INJ;option_DISTINCT;CONS_11;NOT_CONS_NIL] THEN MESON_TAC[]);;

let HT_NAME_KIND = prove
 (`!n names line name. ht_read_name n names line = SOME name ==> ht_kind line = 4`,
  REWRITE_TAC[HT_READ_NAME] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ht_kind;HD;ARITH_EQ]);;

let ht_reader = new_recursive_definition list_RECURSION
 `(ht_reader [] tys tms n names pending =
      if pending = NONE then SOME [] else NONE) /\
  (ht_reader (CONS line lines) tys tms n names pending =
      if ht_kind line = 1 then
        ht_bind (ht_read_tyline tys line)
          (\ty. ht_reader lines (CONS ty tys) tms n names pending)
      else if ht_kind line = 2 then
        ht_bind (ht_read_tmline tys tms line)
          (\tm. ht_reader lines tys (CONS tm tms) n names pending)
      else if ht_kind line = 3 then
        ht_bind pending
          (\r. ht_bind (ht_read_claim tms line)
            (\hp. ht_bind (ht_reader lines tys tms (SUC n) names NONE)
              (\tail. SOME(CONS (r,hp) tail))))
      else if ht_kind line = 4 then
        ht_bind (ht_read_name n names line)
          (\name. ht_reader lines tys tms n (CONS name names) pending)
      else if pending = NONE then
        ht_bind (ht_read_inference tys tms n line)
          (\r. ht_reader lines tys tms n names (SOME r))
      else NONE)`;;


let HT_READER_SOUND = prove
 (`!lines tys tms n names pending ins.
      ht_reader lines tys tms n names pending = SOME ins ==>
      ht_parse lines tys tms n names pending ins`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_reader;ht_parse] THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[HT_OPTION_GUARD;option_INJ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[HT_BIND;HT_READ_TYLINE;HT_READ_TMLINE;HT_READ_INFERENCE;
    HT_READ_CLAIM;EXISTS_PAIR_THM;HT_READ_NAME;option_INJ;option_DISTINCT] THENL
   [DISCH_TAC THEN DISJ1_TAC THEN ASM_MESON_TAC[];
    DISCH_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN ASM_MESON_TAC[];
    DISCH_TAC THEN REPLICATE_TAC 3 DISJ2_TAC THEN DISJ1_TAC THEN ASM_MESON_TAC[];
    DISCH_TAC THEN REPLICATE_TAC 4 DISJ2_TAC THEN ASM_MESON_TAC[];
    DISCH_TAC THEN REPLICATE_TAC 2 DISJ2_TAC THEN DISJ1_TAC THEN ASM_MESON_TAC[]]);;

let HT_READER_COMPLETE = prove
 (`!lines tys tms n names pending ins.
      ht_parse lines tys tms n names pending ins ==>
      ht_reader lines tys tms n names pending = SOME ins`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_reader;ht_parse] THEN REPEAT GEN_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP HT_TYPE_KIND);
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HT_TERM_KIND);
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HT_INFERENCE_KIND);
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HT_CLAIM_KIND);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_EQ;HT_BIND;HT_READ_TYLINE;HT_READ_TMLINE;HT_READ_INFERENCE;
    HT_READ_CLAIM;EXISTS_PAIR_THM;HT_READ_NAME;option_INJ;option_DISTINCT;ht_bind] THEN
  TRY (ASM_REWRITE_TAC[ht_kind;HD;ARITH_EQ;HT_BIND;HT_READ_NAME;CONS_11]) THEN
  ASM_MESON_TAC[]);;


let ht_resolve = new_definition
 `ht_resolve bs =
    ht_bind (ht_read_lines bs) (\lines. ht_reader lines [] [] 0 [] NONE)`;;

let HT_RESOLVE = prove
 (`!bs ins. ht_resolve bs = SOME ins <=>
    ?lines. bs = ht_octets lines /\
            ALL (ALL (\c. 32 <= c /\ c <= 126)) lines /\
            ht_parse lines [] [] 0 [] NONE ins`,
  REWRITE_TAC[ht_resolve;HT_BIND;HT_FRAME;GSYM CONJ_ASSOC] THEN
  MESON_TAC[HT_READER_SOUND;HT_READER_COMPLETE]);;

let HT_RESOLVED_PURE = prove
 (`!bs h p. ht_pure bs h p <=>
    ?ins. ht_resolve bs = SOME ins /\ ht_run ins [] (h,p)`,
  REWRITE_TAC[ht_pure;HT_RESOLVE] THEN MESON_TAC[]);;

let HT_RESOLVED_SOUND = prove
 (`!bs ins h p. ht_resolve bs = SOME ins /\ ht_run ins [] (h,p) ==>
                ht_pure bs h p /\ (h |- p)`,
  MESON_TAC[HT_RESOLVED_PURE;HT_PURE_SOUND]);;

let HT_READER_UNIQUE = prove
 (`!lines tys tms n names pending ins steps.
      ht_parse lines tys tms n names pending ins /\
      ht_parse lines tys tms n names pending steps ==> ins = steps`,
  MESON_TAC[HT_READER_COMPLETE;option_INJ]);;
