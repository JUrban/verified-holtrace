(* The dispatch writes two words in the extension context. The input
   suffix, descriptors, symbol index and ordinary driver state must
   remain readable across those writes. *)
needs "../../proof/outer_select.ml";;

let ht_outer_access = new_definition
 `ht_outer_access pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc <=>
    let ctx = FST layout in
    let body = word_sub stack (word 24) in
    let writes = ht_outer_changes ctx in
    ALL (nonoverlapping (word pc,LENGTH ht_drive_mc)) writes /\
    ALL (nonoverlapping (word_sub body (word 8),8)) writes /\
    ALL (nonoverlapping (symbols,8*SUC nc)) writes /\
    ht_outer_fixed_clear pc ctx root pins ptr ws axs writes /\
    ht_outer_isolated pc stack layout classes cells ends room limit pool base cap lb lc lh ids writes`;;

let ht_outer_tagged_spec =
 `!pc ctx root pins ptr ws axs symbols nc env rest fresh tms k s t.
    ht_outer_extra pc ctx root pins ptr ws axs symbols nc env rest fresh tms NONE s /\
    ALL (nonoverlapping (symbols,8*SUC nc)) (ht_outer_changes ctx) /\
    ht_outer_fixed_clear pc ctx root pins ptr ws axs (ht_outer_changes ctx) /\
    ht_protected (ht_outer_changes ctx) s t /\
    read (memory :> bytes64 (word_add ctx (word 400))) t = word k /\
    read (memory :> bytes64 (word_add ctx (word 392))) t =
       word(bitval(if k = 67 then fresh else ht_outer_flag k fresh)) ==>
    ht_outer_extra pc ctx root pins ptr ws axs symbols nc env rest
       (if k = 67 then fresh else ht_outer_flag k fresh) tms (SOME k) t`;;

let HT_OUTER_TAGGED = prove
 (ht_outer_tagged_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_extra;ht_outer_position;ht_outer_tag] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_FIXED_KEEP THEN MAP_EVERY EXISTS_TAC [`ht_outer_changes ctx`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC;ALL_TAC;
    MATCH_MP_TAC HT_OD_PRESERVE THEN EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HT_PROTECTED_WORDS THEN EXISTS_TAC `ht_outer_changes ctx` THEN ASM_REWRITE_TAC[]] THEN
  W(fun (_,w) ->
    let a = rand(rand(rand(rator(lhs w)))) in
    MP_TAC(SPECL [a;`ht_outer_changes ctx`;`s:x86state`;`t:x86state`] HT_OUTER_WORD)) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ht_outer_changes;ALL] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN NONOVERLAPPING_TAC);;

let ht_outer_dispatch_spec =
 `!pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest fresh tys tms db ns pending
    u input c xs more.
    ht_outer_access pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       root pins ptr ws axs symbols nc /\
    ALL (nonoverlapping (u,LENGTH input)) (ht_outer_changes (FST layout)) /\
    ht_take_record input = SOME(c,xs,more) ==>
    ensures x86
     (\s. ht_outer_route u pc (word_sub stack (word 24)) (FST layout) (SOME(c,xs,more)) s /\
          ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest fresh tms NONE u input (tys,tms,db,ns,pending) s)
     (\s. ht_outer_landing u c xs more pc (word_sub stack (word 24)) (FST layout) fresh s /\
          ht_outer_run pc stack layout classes cells ends room limit pool base cap lb lc lh ids
       ra b x y root pins ptr ws axs symbols nc env rest
      (if val c = 67 then fresh else ht_outer_flag (val c) fresh) tms (SOME(val c)) u input (tys,tms,db,ns,pending) s)
     (ht_outer_writes (FST layout))`;;

let HT_OUTER_DISPATCH = prove
 (ht_outer_dispatch_spec,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_outer_access;LET_DEF;LET_END_DEF;HT_OUTER_SPLIT] THEN
  STRIP_TAC THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_extra;ht_outer_fixed;ht_outer_position]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_extra`) h))) THEN
  FIRST_ASSUM (fun h -> STRIP_ASSUME_TAC(REWRITE_RULE[ht_outer_route;ht_outer_call;FST;SND]
    (check (fun th -> fst(strip_comb(concl th)) = `ht_outer_route`) h))) THEN
  MP_TAC(SPECL [`pc+15185`;ht_t_ctx;`val(c:byte)`;`fresh:bool`] HT_OUTER_SELECT) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ht_outer_fixed_clear] o
       check (fun th -> fst(strip_comb(concl th)) = `ht_outer_fixed_clear`)) THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM (MP_TAC o MATCH_MP HT_RECORD_OPCODE) THEN
    MP_TAC(ISPEC `c:byte` VAL_BOUND) THEN SIMP_TAC[VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_64;ARITH];
    DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN STRIP_TAC THEN ht_og_now THEN
  FIRST_ASSUM (ASSUME_TAC o CONJUNCT2 o MATCH_MP HT_OUTER_WRITES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_OUTER_LANDING THEN MAP_EVERY EXISTS_TAC [`input:byte list`;`s:x86state`];
    MATCH_MP_TAC HT_OUTER_PROTECT THEN
    MAP_EVERY EXISTS_TAC [mk_icomb(`ht_outer_changes`,ht_t_ctx);`s:x86state`];
    MATCH_MP_TAC HT_OUTER_TAGGED THEN EXISTS_TAC `s:x86state`] THEN ASM_REWRITE_TAC[]);;
