(* The vector call and the predicate check run at different stack
   depths. Keep the saved slots, outer return address and code live. *)
needs "../../proof/aparam_code.ml";;

let HT_CODE_FRAME = prove
 (`!writes s t pc code. ht_protected writes s t /\ ALL (nonoverlapping (word pc,LENGTH code)) writes /\
    bytes_loaded s (word pc) code ==> bytes_loaded t (word pc) code`,
  REWRITE_TAC[bytes_loaded;GSYM ht_input] THEN MESON_TAC[HT_PROTECTED_INPUT]);;

let HT_WORD_FRAME = prove
 (`!writes s t a x. ht_protected writes s t /\ ALL (nonoverlapping (a,8)) writes /\
    read (memory :> bytes64 a) s = x ==> read (memory :> bytes64 a) t = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`[(a:int64,8)]`;`writes:(int64#num)list`;`\s. read (memory :> bytes64 a) s = x`;
    `s:x86state`;`t:x86state`] HT_FRAME) THEN ASM_REWRITE_TAC[HT_WORD_FOOTPRINT;ALLPAIRS]);;

let HT_PA_PUSH_KEEP = prove
 (`!stack s t. ht_pa_push stack s t ==> ht_claim_regs s t /\
    ht_protected [(word_sub stack (word 24),24)] s t`,
  REWRITE_TAC[ht_pa_push;ht_claim_regs] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_PA_NEXT_KEEP = prove
 (`!stack s t. ht_pa_next stack s t ==> ht_claim_regs s t /\
    ht_protected [(word_sub stack (word 32),16)] s t`,
  REWRITE_TAC[ht_pa_next;ht_claim_regs] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
  REPEAT CONJ_TAC THEN (HT_PROTECT_TAC ORELSE HT_READ_FRAME_TAC));;

let HT_PA_RETURN_KEEP = prove
 (`!s t. ht_pa_return s t ==> ht_claim_regs s t /\ read memory t = read memory s`,
  REWRITE_TAC[ht_pa_return;ht_claim_regs] THEN HT_READ_FRAME_TAC);;

let ht_pa_area = new_definition
 `ht_pa_area stack = word_sub stack (word 72):int64`;;

let ht_pa_vector = new_definition
 `ht_pa_vector layout stack arr n =
    APPEND (ht_av_writes (word_sub stack (word 24)) arr n)
           (ht_chn_writes layout (word_sub stack (word 24)))`;;

let ht_pa_writes = new_definition
 `ht_pa_writes layout stack arr n =
    CONS (word_sub stack (word 3145800),3145800) (ht_pa_vector layout stack arr n)`;;

let ht_pa_frame = new_definition
 `ht_pa_frame layout stack arr n s t <=>
    ht_claim_regs s t /\ ht_protected (ht_pa_writes layout stack arr n) s t`;;

let HT_PA_TRANS = prove
 (`!layout stack arr n s t u. ht_pa_frame layout stack arr n s t /\ ht_pa_frame layout stack arr n t u ==>
    ht_pa_frame layout stack arr n s u`,
  REWRITE_TAC[ht_pa_frame;ht_claim_regs;ht_protected] THEN MESON_TAC[]);;

let HT_PA_VECTOR_FRAME = prove
 (`!layout stack arr n s t. ht_av_exit layout (word_sub stack (word 24)) arr n s t ==>
    ht_pa_frame layout stack arr n s t`,
  REWRITE_TAC[ht_pa_frame;ht_pa_writes;ht_pa_vector;ht_av_exit;ht_protected;ALL] THEN MESON_TAC[]);;

let HT_PA_STATIC = prove
 (`!layout stack arr n s t. ht_claim_regs s t /\ read memory t = read memory s ==>
    ht_pa_frame layout stack arr n s t`,
  REWRITE_TAC[ht_pa_frame;ht_protected;READ_COMPONENT_COMPOSE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HT_PA_STACK_FRAME = prove
 (`!layout stack arr n s t. ht_claim_regs s t /\
    (ht_protected [(word_sub stack (word 24),24)] s t \/
     ht_protected [(word_sub stack (word 32),16)] s t \/
     ht_protected [(ht_visit_area (ht_pa_area stack),3145768)] s t)
    ==> ht_pa_frame layout stack arr n s t`,
  REWRITE_TAC[ht_pa_frame;ht_pa_writes;ht_pa_area;ht_visit_area;ht_protected;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN NONOVERLAPPING_TAC);;

let ht_pa_saved = new_definition
 `ht_pa_saved stack j r ra s <=>
    read (memory :> bytes64 (word_sub stack (word 16))) s = j /\
    read (memory :> bytes64 (word_sub stack (word 8))) s = r /\
    read (memory :> bytes64 stack) s = ra`;;

let HT_PA_SAVED_FOOTPRINT = prove
 (`!stack j r ra. ht_footprint [(word_sub stack (word 16),24)] (ht_pa_saved stack j r ra)`,
  REWRITE_TAC[ht_footprint;ht_pa_saved] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[ALL;ht_same_words] o
    MATCH_MP HT_AGREE_RANGES) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun h -> MAP_EVERY (fun k -> MP_TAC(SPEC k h)) [`0`;`8`;`16`]) THEN
  REWRITE_TAC[WORD_ADD_0;WORD_RULE `word_add (word_sub (x:int64) y) y = x`;
    WORD_RULE `word_add (word_sub (x:int64) (word 16)) (word 8) = word_sub x (word 8)`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let HT_PA_SAVE = prove
 (`!writes s t stack j r ra. ht_pa_saved stack j r ra s /\ ht_protected writes s t /\
    ALL (nonoverlapping (word_sub stack (word 16),24)) writes ==>
    ht_pa_saved stack j r ra t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_FRAME THEN
  MAP_EVERY EXISTS_TAC [`[(word_sub stack (word 16):int64,24)]`;`writes:(int64#num)list`;`s:x86state`] THEN
  ASM_REWRITE_TAC[HT_PA_SAVED_FOOTPRINT;ALLPAIRS]);;

let ht_pa_site = new_definition
 `ht_pa_site pc stack arr layout a xs row n <=>
    ht_av_site (pc+717) (word_sub stack (word 24)) arr layout a xs row n /\
    ht_known_clear layout [(word_sub stack (word 3145800),3145800)] /\
    ALLPAIRS nonoverlapping [(word pc,1129);(a,LENGTH xs);(row,16*n)]
                            [(word_sub stack (word 3145800),3145800)] /\
    ALLPAIRS nonoverlapping [(word pc,1129);(word_sub stack (word 16),24)]
                            (ht_pa_vector layout stack arr n)`;;

let HT_PA_CLEAR_PARTS = prove
 (`!rs stack. ALLPAIRS nonoverlapping rs [(word_sub stack (word 3145800),3145800)] ==>
    ALLPAIRS nonoverlapping rs [(word_sub stack (word 24),24)] /\
    ALLPAIRS nonoverlapping rs [(word_sub stack (word 32),16)] /\
    ALLPAIRS nonoverlapping rs [(ht_visit_area (ht_pa_area stack),3145768)]`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM;ALLPAIRS;ALL;ht_visit_area;ht_pa_area] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `stack:int64`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let HT_PA_CLEAR = prove
 (`!layout stack. ht_known_clear layout [(word_sub stack (word 3145800),3145800)] ==>
    ht_known_clear layout [(word_sub stack (word 24),24)] /\
    ht_known_clear layout [(word_sub stack (word 32),16)] /\
    ht_known_clear layout [(ht_visit_area (ht_pa_area stack),3145768)]`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_known_clear] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUM_LIST (MAP_EVERY STRIP_ASSUME_TAC o mapfilter (MATCH_MP HT_PA_CLEAR_PARTS)) THEN ASM_REWRITE_TAC[]);;

let HT_PA_SPACE = prove
 (`!pc stack. nonoverlapping (word pc,1129) (word_sub stack (word 3145800),3145800) ==>
    nonoverlapping (word pc,1129) (word_sub stack (word 24),24) /\
    nonoverlapping (word pc,1129) (word_sub stack (word 32),16) /\
    nonoverlapping (word pc,1129) (ht_visit_area (ht_pa_area stack),3145768) /\
    nonoverlapping (word((pc+32)+26),659) (ht_visit_area (ht_pa_area stack),3145768)`,
  REWRITE_TAC[ht_visit_area;ht_pa_area] THEN REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let HT_PA_CODE = prove
 (`!pc stack layout arr n s t. bytes_loaded s (word pc) ht_aparam_mc /\
    nonoverlapping (word pc,1129) (word_sub stack (word 3145800),3145800) /\
    ALL (nonoverlapping (word pc,1129)) (ht_pa_vector layout stack arr n) /\
    ht_pa_frame layout stack arr n s t ==> bytes_loaded t (word pc) ht_aparam_mc`,
  REWRITE_TAC[ht_pa_frame] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HT_CODE_FRAME THEN
  MAP_EVERY EXISTS_TAC [`ht_pa_writes layout stack arr n`;`s:x86state`] THEN
  ASM_REWRITE_TAC[fst HT_APARAM_EXEC;ht_pa_writes;ALL]);;
