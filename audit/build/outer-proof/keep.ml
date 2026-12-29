(* The driver cannot invalidate the shared state by spilling a return
   address. This also applies to the prologue's register saves. *)
needs "../outer-proof/handler.ml";;

let HT_KEEP_LAYOUT = prove
 (`!layout us vs a n s t. ht_decls layout us vs s /\ ht_protected [(a,n)] s t /\
    ALL (nonoverlapping (a,n)) (ht_regions layout) ==>
    ht_decls layout us vs t`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_decls;ht_regions;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`names:num->string->bool`;`types:num->type->bool`;`nodes:num->term->bool`] THEN
  REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC HT_KEEP_TERMS ORELSE MATCH_MP_TAC HT_KEEP_NAMES ORELSE
   MATCH_MP_TAC HT_KEEP_TYPES) THEN
  MAP_EVERY EXISTS_TAC [`[(a:int64,n:num)]`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ht_name_regions;ht_type_regions;ht_term_regions;ALLPAIRS;ALL] THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_KEEP_POINTER = prove
 (`!layout a n s t classes. read (memory :> bytes64 (word_add (FST layout) (word 144))) s = classes /\
    ht_protected [(a,n)] s t /\ ALL (nonoverlapping (a,n)) (ht_regions layout) ==>
    read (memory :> bytes64 (word_add (FST layout) (word 144))) t = classes`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_regions;FST;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun (_,w) ->
    let addr = rand(rand(lhand(lhand w))) in
    FIRST_X_ASSUM (fun th -> MP_TAC (SPECL [addr;`8`] th))) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes64;READ_COMPONENT_COMPOSE]) THEN
  REWRITE_TAC[bytes64;READ_COMPONENT_COMPOSE] THEN ASM_MESON_TAC[]);;

let HT_DRIVE_MEMORY = prove
 (`!layout stack classes pc us vs s t.
    ht_place layout pc stack classes /\ ht_drive_frame stack s t /\
    ht_static pc classes s /\ ht_decls layout us vs s /\
    read (memory :> bytes64 (word_add (FST layout) (word 144))) s = classes
    ==> ht_static pc classes t /\ ht_decls layout us vs t /\
        read (memory :> bytes64 (word_add (FST layout) (word 144))) t = classes`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_DRIVE_PROTECTED) THEN
  UNDISCH_TAC `ht_place layout pc stack classes` THEN
  REWRITE_TAC[ht_place;ht_scratch;ALLPAIRS;ALL;ht_regions] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (nonoverlapping (word_sub stack (word 16),16)) (ht_regions layout)`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM (fun th -> MP_TAC (MATCH_MP HT_CURSOR_SUB
      (CONJ th (ARITH_RULE `208 + 16 <= 256`)))) THEN
    REWRITE_TAC[WORD_RULE `word_add (word_sub s (word 224)) (word 208):int64 = word_sub s (word 16)`];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HT_KEEP_STATIC THEN
    MAP_EVERY EXISTS_TAC [`[(word_sub stack (word 16):int64,16)]`;`s:x86state`] THEN
    ASM_REWRITE_TAC[ALLPAIRS;ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ASM_MESON_TAC[HT_KEEP_LAYOUT];ASM_MESON_TAC[HT_KEEP_POINTER]]);;

(* Dispatch and queue fallthrough preserve the registers and auxiliary
   state without running the declaration wrappers. *)
let ht_aux_drive = new_definition
 `ht_aux_drive stack aux keep <=>
    !s t. ht_drive_frame stack s t ==>
       (keep s ==> keep t) /\
       (!st:int64#byte list#type list#term list#(term list#term)list#(num list)list#ht_rule option.
          aux st s ==> aux st t)`;;

let HT_AUX_DRIVE = prove
 (`!layout stack aux keep. ht_aux_frame layout stack aux keep ==> ht_aux_drive stack aux keep`,
  SIMP_TAC[ht_aux_frame;ht_aux_drive]);;

let HT_READY_CORE = prove
 (`!pc stack layout classes aux keep.
    ht_place layout pc stack classes /\ ht_aux_drive stack aux keep ==>
    !s t. ht_drive_frame stack s t ==>
       (keep s ==> keep t) /\
       (!a bs st. ht_ready pc stack layout classes aux keep a bs st s ==>
                  ht_ready pc stack layout classes aux keep a bs st t)`,
  REWRITE_TAC[ht_aux_drive;HT_READY_PARTS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM (fun th -> FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THEN ASM_MESON_TAC[HT_DRIVE_MEMORY]);;

let HT_READY_DRIVE = prove
 (`!pc stack layout classes aux keep.
    ht_place layout pc stack classes /\ ht_aux_frame layout stack aux keep ==>
    !s t. ht_drive_frame stack s t ==>
       (keep s ==> keep t) /\
       (!a bs st. ht_ready pc stack layout classes aux keep a bs st s ==>
                  ht_ready pc stack layout classes aux keep a bs st t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_READY_CORE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_AUX_DRIVE THEN
  EXISTS_TAC(mk_var("layout",type_of ht_layout_tm)) THEN ASM_REWRITE_TAC[]);;

let HT_SAVED = prove
 (`!stack ra b x y writes s t.
    ht_drive_saved stack ra b x y s /\
    ht_protected writes s t /\ ALL (nonoverlapping (word_sub stack (word 24),32)) writes
    ==> ht_drive_saved stack ra b x y t`,
  REWRITE_TAC[ht_drive_saved] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (MP_TAC o MATCH_MP HT_PROTECTED_WORDS)) THEN
  REWRITE_TAC[ht_same_words] THEN
  DISCH_THEN(fun th -> MAP_EVERY (MP_TAC o C SPEC th) [`0`;`8`;`16`;`24`]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub a (word 24)) (word 24):int64 = a`;
              WORD_RULE `word_add (word_sub a (word 24)) (word 16):int64 = word_sub a (word 8)`;
              WORD_RULE `word_add (word_sub a (word 24)) (word 8):int64 = word_sub a (word 16)`;
              WORD_ADD_0] THEN ASM_MESON_TAC[]);;

let HT_DRIVE_SAVED = prove
 (`!stack ra b x y s t. ht_drive_frame (word_sub stack (word 24)) s t ==>
    ht_drive_saved stack ra b x y s ==> ht_drive_saved stack ra b x y t`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP HT_DRIVE_PROTECTED) THEN
  DISCH_TAC THEN MATCH_MP_TAC HT_SAVED THEN
  MAP_EVERY EXISTS_TAC [`[(word_sub (word_sub stack (word 24)) (word 16):int64,16)]`;`s:x86state`] THEN
  ASM_REWRITE_TAC[ALL] THEN NONOVERLAPPING_TAC);;

let HT_SCRATCH_SAVED = prove
 (`!layout stack pc classes. ht_place layout pc stack classes ==>
     ALL (nonoverlapping (stack,32)) (ht_scratch layout stack)`,
  REWRITE_TAC[ht_place;ht_scratch;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
  FIRST_X_ASSUM (fun th -> MP_TAC (MATCH_MP HT_CURSOR_SUB
    (CONJ th (ARITH_RULE `224 + 32 <= 256`)))) THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub s (word 224)) (word 224):int64 = s`]);;

let HT_WRAPPER_SAVED = prove
 (`!layout stack pc classes ra b x y.
    ht_place layout pc (word_sub stack (word 24)) classes ==>
    !s t. ht_wrapper_frame layout (word_sub (word_sub stack (word 24)) (word 8)) s t ==>
        ht_drive_saved stack ra b x y s ==> ht_drive_saved stack ra b x y t`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP HT_SCRATCH_SAVED) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP HT_WRAPPER_PROTECTED) THEN
  DISCH_TAC THEN MATCH_MP_TAC HT_SAVED THEN ASM_MESON_TAC[]);;

let ht_aux_stable = new_definition
 `ht_aux_stable layout stack aux <=>
    ht_advances layout stack aux /\
    (!s t. ht_drive_frame stack s t ==> !st. aux st s ==> aux st t)`;;

let HT_AUX_FRAME = prove
 (`!pc layout stack classes aux ra b x y.
    ht_place layout pc (word_sub stack (word 24)) classes /\
    ht_aux_stable layout (word_sub stack (word 24)) aux ==>
    ht_aux_frame layout (word_sub stack (word 24)) aux (ht_drive_saved stack ra b x y)`,
  REWRITE_TAC[ht_aux_stable;ht_aux_frame] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_WRAPPER_SAVED) THEN ASM_MESON_TAC[HT_DRIVE_SAVED]);;
