(* The publication point of an A update. On success both directories
   denote exactly the extended theory and two manifest rows are retired. *)
needs "../../proof/ainsert_live.ml";;

let HT_AW_LIMIT_FRAME = prove
 (`!ctx p q s t.
    (MAYCHANGE [RIP;RSP;RAX;R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s t
    ==> ht_aw_frame ctx p q s t`,
  REWRITE_TAC[ht_aw_frame;ht_aw_writes] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  CONJ_TAC THENL [HT_READ_FRAME_TAC;HT_PROTECT_TAC]);;

let ht_ainsert_spec =
 `!pc stack ra ctx buf p q pin f g rest ds tms prior types rs mark limit
      n k absn repn vs pred j st abstr absfn repfn a raw.
    LENGTH(ht_operators ds) <= limit /\ limit < 2 EXP 64 /\
    (LENGTH(ht_operators ds) < limit ==>
      ht_aw_site pc stack ctx p q buf /\ ht_aw_clear ctx p q rs pin (CONS f (CONS g rest)) a (LENGTH raw)) /\
    (!i x. prior i x ==> types i x) /\ ht_aw_ids types k vs pred st abstr absfn repfn /\
    ht_slot tms j pred /\ j < 2 EXP 64 /\ LENGTH vs < 2 EXP 64 /\ LENGTH raw < 2 EXP 64
    ==> ensures x86
     (\s. ht_aw_regs pc stack ra ctx buf (word(LENGTH vs)) (word j) st abstr absfn repfn s /\
          ht_ds_rows a raw (ht_aj_fields n absn repn vs) buf s /\
          ht_aw_live ctx ds tms prior rs (word_add p (word 32)) (word_add q (word 64))
            pin (CONS f (CONS g rest)) mark limit s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (if LENGTH(ht_operators ds) < limit then
            read RAX s = word 1 /\ read (memory :> bytes64 (word_add ctx (word 392))) s = word 2 /\
            ?more. ht_aw_grows rs more p q a (LENGTH raw) /\
             ht_aw_live ctx (CONS (HSubset n k absn repn vs pred) ds) tms types more p q
               (word_add pin (word 96)) rest mark limit s
           else read RAX s = word 0))
     (ht_aw_frame ctx p q)`;;

let HT_AINSERT_MACHINE = prove
 (ht_ainsert_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AW_CURSORS) THEN
  ASM_CASES_TAC `LENGTH(ht_operators ds) < limit` THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `LENGTH(ht_operators ds) < limit`));
    MP_TAC (INST [`LENGTH(ht_operators ds)`,`n:num`] (SPEC_ALL HT_AW_LIMIT)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN HT_CHAIN_TAC] THENL
     [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_aw_regs]) THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_aw_cursors]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN
    MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_AW_LIMIT_FRAME THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC (SPEC_ALL HT_AW_DECODE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC (SPECL [`pc:num`;`stack:int64`;`ra:int64`;`ctx:int64`;`buf:int64`;
    `word(LENGTH(vs:string list)):int64`;`word j:int64`;`st:int64`;`abstr:int64`;`absfn:int64`;`repfn:int64`;
    `p:int64`;`q:int64`;`pin:int64`;`LENGTH(ht_operators ds)`;`limit:num`;
    mk_icomb(`LENGTH:A list->num`,mk_var("rest",type_of ht_nm_pins));
    `a:int64`;`word(LENGTH(xs:byte list)):int64`;`b:int64`;`word(LENGTH(ys:byte list)):int64`;
    `c:int64`;`word(LENGTH(zs:byte list)):int64`] HT_AW_WRITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (ASSUME_TAC o MATCH_MP HT_AW_FRAME)) THEN
  MP_TAC (INST [`LENGTH(raw:byte list)`,`len:num`] (SPEC_ALL HT_AW_STILL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC (INST [`ht_aw_writes ctx p q`,`ws:(int64#num)list`] (SPEC_ALL HT_AW_SLICES_KEEP)) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_aw_frame]) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_aw_clear]) THEN ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC (INST [`t:x86state`,`s:x86state`] (SPEC_ALL HT_AW_EXTEND)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC] THEN
  MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ht_aw_more rs p q a b c xs ys zs` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_AW_GROWS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] HT_AW_NEW) THEN ASM_SIMP_TAC[]]);;
