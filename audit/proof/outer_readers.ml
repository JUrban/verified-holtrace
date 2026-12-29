(* Obtain the exact comparison and scanner preconditions at the
   current record, for either side of the descriptor cursor. *)
needs "../../proof/outer_declarations.ml";;
needs "../../proof/outer_compare.ml";;

let ht_outer_read_place = new_definition
 `ht_outer_read_place a bs pc stack layout classes root pins <=>
    let callsp = word_sub (word_sub stack (word 24)) (word 8) in
    ht_outer_compare_place pc callsp layout root pins /\
    nonoverlapping (word_sub callsp (word 24),24) (word(pc+15185),3578) /\
    nonoverlapping (word_sub callsp (word 24),24) (classes,512) /\
    ALL (nonoverlapping (a,LENGTH(bs:byte list)))
      [(word_sub callsp (word 24),24);(ht_oc_area callsp,3146120)]`;;

let ht_outer_readers_spec =
 `!a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole goal
    u input c xs more env rest fresh tys tms db ns pending s i intro na ys ip iw tp tw.
    ht_outer_common a bs pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc whole goal /\
    ht_outer_read_place a bs pc stack layout classes root pins /\
    ht_outer_suffix a bs u input /\ ht_outer_arrived pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc whole
        u input c xs more env rest fresh tys tms db ns pending s /\
    i < LENGTH pins /\ EL i pins = ((na,ys),(ip,iw),(tp,tw)) /\
    LENGTH env = (if intro then i else SUC i) /\
    LENGTH ys < 2 EXP 64 /\ LENGTH iw < 2 EXP 64 /\ LENGTH tw < 2 EXP 64 ==>
    ?names types nodes nb tb mb.
    ht_sg_stores layout tys tms names types nodes s /\
    ht_oc_ready intro (pc+15185) (pc+6691) (word_sub (word_sub stack (word 24)) (word 8)) (FST layout)
      (ht_pin_at root (LENGTH env)) nb tb mb (if intro then ip else tp) (if intro then iw else tw) names types nodes tms s /\
    ht_ox_source intro (pc+15185) (word_sub (word_sub stack (word 24)) (word 8)) (FST layout)
      (ht_pin_at root (LENGTH env)) (word_add u (word 1)) xs
      (if intro then na else word 0) (if intro then ys else []) classes (LENGTH tms) s`;;

let HT_OUTER_READERS = prove
 (ht_outer_readers_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_read_place;ht_outer_arrived;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o MATCH_MP HT_OUTER_DATA) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[HT_OUTER_SPLIT;ht_outer_extra;ht_outer_fixed;ht_outer_position]
      (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_run`) h))) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_landing]
      (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_landing`) h))) THEN
  FIRST_ASSUM (fun h ->
    ASSUME_TAC (CONJUNCT1(MATCH_MP HT_OUTER_STASH h)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[HT_OUTER_VIEW;ht_outer_base;ht_static] h)) THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun d ->
    STRIP_ASSUME_TAC (MATCH_MP HT_TERM_COUNT (CONJ p d)))) THEN
  FIRST_ASSUM (fun p -> FIRST_ASSUM (fun q ->
    STRIP_ASSUME_TAC(MATCH_MP HT_OUTER_CURSOR (CONJ p q)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_SG_STORES) THEN
  FIRST_ASSUM (fun h -> ASSUME_TAC(REWRITE_RULE[ht_sg_equipped]
    (CONJUNCT1(CONJUNCT2(CONJUNCT2(REWRITE_RULE[ht_outer_common] h)))))) THEN
  MP_TAC(SPECL ([`a:int64`;`bs:byte list`] @ ht_outer_row @
    [`[(word_sub (word_sub (word_sub stack (word 24)) (word 8)) (word 24),24);
       (ht_oc_area (word_sub (word_sub stack (word 24)) (word 8)),3146120)]`]) HT_OUTER_PAYLOAD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[ALL] THEN STRIP_TAC] THEN
  let args = [mk_var("layout",type_of ht_layout_tm);`tys:type list`;`tms:term list`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] in
  let sp = `word_sub (word_sub stack (word 24)) (word 8):int64` in
  let cmp = SPECL (args @ [`pc:num`;sp;`root:int64`;`pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`;
    `i:num`;`(ht_pin_at root (LENGTH(env:(string#term)list))):int64`;`intro:bool`;`na:int64`;`ys:byte list`;`ip:int64`;`iw:int16 list`;
    `tp:int64`;`tw:int16 list`;`word_add u (word 1):int64`;`xs:byte list`;`classes:int64`;`s:x86state`]) HT_OUTER_COMPARE in
  let oc = snd(strip_comb(lhand(rand(concl cmp)))) in
  MAP_EVERY EXISTS_TAC (tl(tl(tl args)) @ [el 6 oc;el 7 oc;el 8 oc]) THEN
  MP_TAC cmp THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ARITH_RULE `pc + 6622 = (pc + 568) + 6054`]]);;
