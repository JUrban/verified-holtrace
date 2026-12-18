(* The definition and its t claim compare against two different
   fields of the same descriptor, on opposite sides of its cursor. *)
needs "../../proof/outer_declarations.ml";;

let ht_outer_compare_place = new_definition
 `ht_outer_compare_place pc stack layout root pins <=>
    let area = ht_oc_area stack,49544 in
    ht_space layout /\
    ALL (nonoverlapping area) (ht_regions layout) /\
    ALL (nonoverlapping area)
      [(word(pc+15185),3400);(FST layout,408);(word(pc+6691),316)] /\
    ht_pins_clear root pins [area]`;;

let ht_outer_refs_spec =
 `!layout tys tms names types nodes s t stack.
    ht_space layout /\ ht_sg_stores layout tys tms names types nodes s /\
    ALL (nonoverlapping (ht_oc_area stack,49544)) (ht_regions layout) /\
    nonoverlapping (ht_oc_area stack,49544) (FST layout,408) /\
    ht_protected [(ht_oc_area stack,49544)] s t ==>
    let ctx = FST layout in
    let fetch = \x. read (memory :> bytes64 x) s in
    let nb = fetch ctx in
    let tb = fetch (word_add ctx (word 32)) in
    let mb = fetch (word_add ctx (word 64)) in
    read (memory :> bytes64 ctx) t = nb /\
    read (memory :> bytes64 (word_add ctx (word 32))) t = tb /\
    read (memory :> bytes64 (word_add ctx (word 64))) t = mb /\
    ht_goal_graph nb tb mb names types nodes t /\
    (!i x. ht_slot tms i x ==> nodes (val(word_ushr (ht_og_slot ctx i t) 32)) x) /\
    ht_od_graph ctx names types nodes t`;;

let HT_OUTER_CTX_WORDS = prove
 (`!ctx area:int64. nonoverlapping (area,49544) (ctx,408) ==>
    nonoverlapping (ctx,8) (area,49544) /\
    nonoverlapping (word_add ctx (word 32),8) (area,49544) /\
    nonoverlapping (word_add ctx (word 64),8) (area,49544) /\
    nonoverlapping (word_add ctx (word 368),8) (area,49544) /\
    nonoverlapping (word_add ctx (word 376),8) (area,49544) /\
    nonoverlapping (word_add ctx (word 384),8) (area,49544)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_OUTER_REFS = prove
 (ht_outer_refs_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  let args = [mk_var("layout",type_of ht_layout_tm);`tys:type list`;`tms:term list`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] in
  MP_TAC(SPECL (args @ [`ht_oc_area stack`;`49544`;`s:x86state`;`t:x86state`]) HT_SG_STABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL (args @ [`t:x86state`]) HT_SG_TABLES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (args @ [`tb:int64`;`t:x86state`]) HT_OUTER_GRAPH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_CTX_WORDS) THEN
  MAP_EVERY (fun q ->
    MP_TAC(SPECL [q;`[(ht_oc_area stack,49544)]`;`s:x86state`;`t:x86state`] HT_OUTER_WORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL];DISCH_THEN (SUBST1_TAC o SYM)])
    [ht_t_ctx;mk_comb(mk_comb(`word_add:int64->int64->int64`,ht_t_ctx),`word 32:int64`);
     mk_comb(mk_comb(`word_add:int64->int64->int64`,ht_t_ctx),`word 64:int64`)] THEN
  ASM_REWRITE_TAC[]);;

let HT_OUTER_DESCRIPTOR = prove
 (`!pins i name rhs. i < LENGTH pins /\ ALL ht_pin_bounds pins /\
    ht_pin_text (EL i pins) = ht_fp_format rhs name ==>
    ?na ys ip iw tp tw.
       EL i pins = ((na,ys),(ip,iw),(tp,tw)) /\
       LENGTH ys < 2 EXP 64 /\ LENGTH iw < 2 EXP 64 /\ LENGTH tw < 2 EXP 64 /\
       MAP val ys = ht_text name /\
       MAP val iw = FST(SND(ht_fp_format rhs name)) /\
       MAP val tw = SND(SND(ht_fp_format rhs name))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_EL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ht_pin_text (EL i pins) = ht_fp_format rhs name` THEN
  SPEC_TAC (`EL i (pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)`,`row:(int64#byte list)#(int64#int16 list)#int64#int16 list`) THEN
  MP_TAC(ISPEC `rhs:term option` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM;ht_pin_bounds;ht_pin_text;ht_fp_format;ht_declaration_pin;PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`p1:int64`;`p2:byte list`;`p1':int64`;`p2':int16 list`;`p1'':int64`;`p2'':int16 list`] THEN ASM_REWRITE_TAC[]);;

let ht_outer_pin_read_spec =
 `!root pins i pin intro na ys ip iw tp tw area s.
    i < LENGTH pins /\ EL i pins = ((na,ys),(ip,iw),(tp,tw)) /\
    pin = ht_pin_at root (if intro then i else SUC i) /\
    ht_pins root pins s /\ ht_pins_clear root pins [(area,49544)] ==>
    nonoverlapping (area,49544) (ht_oc_pin intro pin,16) /\
    read (memory :> bytes64 (ht_oc_pin intro pin)) s = (if intro then ip else tp) /\
    read (memory :> bytes64 (word_add (ht_oc_pin intro pin) (word 8))) s =
      word(LENGTH(if intro then iw else tw)) /\
    ht_ex_words (if intro then ip else tp) (if intro then iw else tw) s /\
    (intro ==> read (memory :> bytes64 pin) s = na /\
      read (memory :> bytes64 (word_add pin (word 8))) s = word(LENGTH ys) /\ ht_input s na ys)`;;

let HT_OUTER_PIN_READ = prove
 (ht_outer_pin_read_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_pins;ht_pins_clear] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`[(area:int64,49544)]`;`root:int64`;`LENGTH(pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list)`;`i:num`] HT_PIN_ROW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[ALL]] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (fun h -> let th = SPEC `i:num` h in
    if fst(strip_comb(rand(concl th))) = `ht_pin_fields` then MP_TAC th else failwith "row") THEN
  ASM_REWRITE_TAC[ht_pin_fields] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP
    (prove (`!p area:int64. nonoverlapping (p,48) (area,49544) ==>
       nonoverlapping (area,49544) (word_add p (word 16),16) /\
       nonoverlapping (area,49544) (word_add p (word 32),16)`,
       REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC))) THEN
  BOOL_CASES_TAC `intro:bool` THEN ASM_REWRITE_TAC[ht_oc_pin;CONJUNCT2(SPEC_ALL HT_PIN_CURSOR);
     GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH]);;

let ht_outer_compare_spec =
 `!layout tys tms names types nodes pc stack root pins i pin intro
      na ys ip iw tp tw u xs classes s.
    ht_outer_compare_place pc stack layout root pins /\
    nonoverlapping (word_sub stack (word 24),24) (word(pc+15185),3400) /\
    nonoverlapping (word_sub stack (word 24),24) (classes,512) /\
    nonoverlapping (word_sub stack (word 24),24) (u,LENGTH xs) /\
    nonoverlapping (u,LENGTH xs) (ht_oc_area stack,49544) /\
    i < LENGTH pins /\ EL i pins = ((na,ys),(ip,iw),(tp,tw)) /\
    pin = ht_pin_at root (if intro then i else SUC i) /\
    LENGTH ys < 2 EXP 64 /\ LENGTH iw < 2 EXP 64 /\ LENGTH tw < 2 EXP 64 /\
    LENGTH xs < 2 EXP 64 - 1 /\ LENGTH tms < 2 EXP 64 /\
    ht_pins root pins s /\ ht_sg_stores layout tys tms names types nodes s /\
    bytes_loaded s (word(pc+15185)) ht_opaquegate_mc /\
    bytes_loaded s (word(pc+6691)) ht_expect_mc /\
    read (memory :> bytes64 (word_add (FST layout) (word 376))) s = pin /\
    read (memory :> bytes64 (word_add (FST layout) (word 128))) s = word(LENGTH tms) /\
    read (memory :> bytes64 (word_add (FST layout) (word 144))) s = classes /\
    ht_input s u xs /\ ht_digits classes s /\ ht_shorts classes s ==>
    ht_oc_ready intro (pc+15185) (pc+6691) stack (FST layout) pin
      (read (memory :> bytes64 (FST layout)) s)
      (read (memory :> bytes64 (word_add (FST layout) (word 32))) s)
      (read (memory :> bytes64 (word_add (FST layout) (word 64))) s)
      (if intro then ip else tp) (if intro then iw else tw) names types nodes tms s /\
    ht_ox_source intro (pc+15185) stack (FST layout) pin u xs
      (if intro then na else word 0) (if intro then ys else []) classes (LENGTH tms) s`;;

let HT_OUTER_COMPARE = prove
 (ht_outer_compare_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_compare_place;LET_DEF;LET_END_DEF;ALL] THEN STRIP_TAC THEN
  let row t = SPECL [`root:int64`;`pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`;`i:num`;`pin:int64`;`intro:bool`;
      `na:int64`;`ys:byte list`;`ip:int64`;`iw:int16 list`;`tp:int64`;`tw:int16 list`;
      `ht_oc_area stack`;t] HT_OUTER_PIN_READ in
  MP_TAC(row `s:x86state`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  REWRITE_TAC[ht_oc_ready;ht_ox_source;ALL] THEN
  SUBGOAL_THEN `LENGTH(if intro then iw else tw:int16 list) < 2 EXP 64 /\
    LENGTH(if intro then ys else []:byte list) < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_RULE) THEN TRY (FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
  X_GEN_TAC `t:x86state` THEN DISCH_TAC THEN
  let w = `[(ht_oc_area stack,49544)]` and s = `s:x86state` and t = `t:x86state` in
  MP_TAC(row t) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_PINS_KEEP THEN
    MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL ([mk_var("layout",type_of ht_layout_tm);`tys:type list`;`tms:term list`;
    `names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] @ [s;t;`stack:int64`]) HT_OUTER_REFS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC] THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_OUTER_CTX_WORDS) THEN
  MP_TAC(SPECL [mk_comb(mk_comb(`word_add:int64->int64->int64`,ht_t_ctx),`word 376:int64`);w;s;t] HT_OUTER_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL];DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM (fun h -> if is_eq(concl h) && lhs(concl h) = `pin:int64` then ALL_TAC else failwith "pin") THEN
  ASM_REWRITE_TAC[] THEN
  let keep = REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MATCH_MP_TAC HT_PROTECTED_INPUT THEN
    MAP_EVERY EXISTS_TAC [w;s] THEN ASM_REWRITE_TAC[ALL;fst HT_EXPECT_EXEC;fst HT_OG_EXEC;ht_input;GSYM bytes_loaded] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[] in
  REPEAT CONJ_TAC THEN FIRST
   [keep;DISCH_THEN (fun h -> RULE_ASSUM_TAC(REWRITE_RULE[h]) THEN ASM_REWRITE_TAC[h])]);;
