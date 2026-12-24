(* The successful type-builder registers establish all four ID
   premises of the table update. Preserve their meanings on return. *)
needs "../../proof/ainstall_pass.ml";;

let ht_al_put = new_definition
 `ht_al_put pc stack ctx layout p q buf rs pin pins a len <=>
    ht_aw_site (pc+21) stack ctx p q buf /\ ht_aw_clear ctx p q rs pin pins a len /\
    ALLPAIRS nonoverlapping (ht_regions layout) (ht_aw_writes ctx p q)`;;

let HT_AL_PIECE = prove
 (`!pc stack ctx layout p q buf rs pin pins a len i m.
    ht_al_put pc stack ctx layout p q buf rs pin pins a len /\ i + m <= len ==>
    ht_aw_site (pc+21) stack ctx p q buf /\
    ht_aw_clear ctx p q rs pin pins (word_add a (word i)) m`,
  REWRITE_TAC[ht_al_put;ht_aw_clear] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_FRAME_SUBRANGE THEN EXISTS_TAC `len:num` THEN ASM_REWRITE_TAC[]);;

let ht_al_done = new_definition
 `ht_al_done ctx layout ds d tys tms prior old rs p q pin rest mark cap a len s <=>
    LENGTH(ht_operators ds) < cap /\
    read RAX s = word 1 /\ read (memory :> bytes64 (word_add ctx (word 392))) s = word 2 /\
    ?more types. (!i x. prior i x ==> types i x) /\ ht_aw_grows rs more p q a len /\
      ht_aw_live ctx (CONS d ds) tms types more p q (word_add pin (word 96)) rest mark cap s /\
      ht_known types old layout tys tms s`;;

let ht_al_write_spec =
 `!pc stack ra ctx layout ds tys tms prior old rs p q pin f g rest mark cap
    a len buf i zs name absn repn vs j idx ty pred.
    LENGTH(ht_operators ds) <= cap /\ cap < 2 EXP 64 /\
    (LENGTH(ht_operators ds) < cap ==> ht_al_put pc stack ctx layout p q buf rs pin
      (CONS f (CONS g rest)) a len) /\
    ht_slot tms j pred /\ typeof pred = Fun ty Bool /\ j < 2 EXP 64 /\
    LENGTH vs < 2 EXP 64 /\ i + LENGTH zs <= len /\ len < 2 EXP 64 ==>
    ensures x86
     (\s. read RIP s = word(pc+21) /\ read RSP s = stack /\ ~(read RAX s = word 0) /\
          ht_al_live pc stack ra ctx ds tms prior rs (word_add p (word 32)) (word_add q (word 64))
            pin (CONS f (CONS g rest)) mark cap s /\
          ht_al_built layout prior old tys tms a buf i zs name absn repn vs j idx ty s)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/
           ht_al_done ctx layout ds (HSubset name idx absn repn vs pred) tys tms prior old rs
             p q pin rest mark cap a len s))
     (ht_al_frame (ht_aw_writes ctx p q))`;;

let ht_al_row = `f:(int64#byte list)#(int64#int16 list)#int64#int16 list`;;
let ht_al_rest = mk_var("rest",type_of ht_nm_pins);;
let ht_al_types_tm = `ht_at_ids prior idx (MAP Tyvar vs) ty s`;;

let HT_AL_WRITE = prove
 (ht_al_write_spec,
  REWRITE_TAC[ensures] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_al_live]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `~(read RAX s = word 0)`] o GEN_REWRITE_RULE I [ht_al_built]) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_AL_INSERT_BYTES) THEN
  MP_TAC(INST [`idx:num`,`k:num`;`ty:type`,`rep:type`] (SPEC_ALL HT_AW_IDS)) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc+21`;`stack:int64`;`ra:int64`;`ctx:int64`;`buf:int64`;`p:int64`;`q:int64`;
    `pin:int64`;ht_al_row;mk_var("g",type_of ht_al_row);ht_al_rest;`ds:ht_entry list`;`tms:term list`;
    `prior:num->type->bool`;ht_al_types_tm;`rs:(int64#num)list`;`mark:num`;`cap:num`;
    `name:string`;`idx:num`;`absn:string`;`repn:string`;`vs:string list`;`pred:term`;`j:num`;
    `read R11 s`;`read R14 s`;`read R15 s`;`read RAX s`;`word_add a (word i):int64`;`zs:byte list`]
    HT_AINSERT_MACHINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC HT_AL_PIECE THEN MAP_EVERY EXISTS_TAC [ht_chn_layout;`len:num`] THEN
      ASM_SIMP_TAC[];ASM_ARITH_TAC];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[ht_aw_regs];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) ASSUME_TAC) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_aw_frame]) THEN
  COND_CASES_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
  ASM_REWRITE_TAC[ht_al_frame] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[ht_al_done] THEN
  MAP_EVERY EXISTS_TAC [`more:(int64#num)list`;ht_al_types_tm] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HT_AL_GROWS THEN MAP_EVERY EXISTS_TAC [`i:num`;`LENGTH(zs:byte list)`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_FRAME THEN MAP_EVERY EXISTS_TAC
      [`ht_regions layout`;`ht_aw_writes ctx p q`;`s:x86state`] THEN
    ASM_REWRITE_TAC[HT_KNOWN_FOOTPRINT] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_al_put] o
      C MATCH_MP (ASSUME `LENGTH(ht_operators ds) < cap`)) THEN ASM_REWRITE_TAC[]]);;
