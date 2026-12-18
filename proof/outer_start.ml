(* The record parser and the two extension calls use the driver in
   opaquedrive.o. The initial bytes and saved-register exit are shared. *)
needs "../outer-proof/drive_verify.ml";;
needs "../../proof/opaque_stream.ml";;
needs "../../proof/flex_plan.ml";;

let ht_outer_drain = new_definition
 `ht_outer_drain bs st =
    ht_bind (ht_lines (MAP val (bs:byte list))) (\ls. ht_opaque_fold ls st)`;;

let HT_OUTER_EMPTY = prove
 (`!st. ht_outer_drain [] st = ht_opaque_finish st`,
  REWRITE_TAC[ht_outer_drain;MAP;ht_lines;ht_bind;ht_opaque_fold]);;

let HT_OUTER_STEP = prove
 (`!bs c xs rest st st' g.
    ht_take_record bs = SOME(c,xs,rest) /\
    ht_opaque_advance (CONS (val c) (MAP val xs)) st = SOME st' /\
    ht_outer_drain rest st' = SOME g ==>
    ht_outer_drain bs st = SOME g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_drain;HT_BIND;HT_TAKE_RECORD] THEN STRIP_TAC THEN
  EXISTS_TAC `CONS (CONS (val (c:byte)) (MAP val (xs:byte list))) (x:(num list)list)` THEN
  ASM_REWRITE_TAC[HT_TAKE_LINES;ht_opaque_fold;ht_bind] THEN
  MAP_EVERY EXISTS_TAC [`CONS (c:byte) xs`;`rest:byte list`] THEN ASM_REWRITE_TAC[MAP]);;

let ht_outer_stream = new_definition
 `ht_outer_stream bs = ht_bind (ht_strip ht_magic bs)
    (\rest. ht_outer_drain rest ht_opaque_initial)`;;

let HT_OUTER_STREAM = prove
 (`!bs. ht_outer_stream bs = ht_opaque_check (MAP val bs)`,
  GEN_TAC THEN MATCH_MP_TAC (MESON[cases "option"]
    `(!goal:(string#term)list#term list#term. (w = SOME goal <=> z = SOME goal)) ==> w = z`) THEN
  SIMP_TAC[ht_outer_stream;ht_outer_drain;ht_opaque_check;HT_BIND;HT_STRIP;HT_HEADER_BODY] THEN MESON_TAC[]);;

let ht_outer_resume = new_definition
 `ht_outer_resume a bs pc stack ctx s <=>
     bytes_loaded s (word pc) ht_drive_mc /\
     read RIP s = word(pc + 59) /\ read RSP s = stack /\ read RBX s = ctx /\
     read R12 s = a /\ read R13 s = word(LENGTH bs) /\ ht_input s a bs`;;

let HT_OUTER_RESUME = prove
 (`!a bs pc stack ctx.
    ensures x86 (\s. ht_outer_resume a bs pc stack ctx s)
      (\s. ht_drive_next a bs pc stack ctx s)
      (ht_drive_frame stack)`,
  REWRITE_TAC[ht_outer_resume;ht_drive_frame;ht_drive_next;SOME_FLAGS;ht_input] THEN
  REPEAT GEN_TAC THEN X86_SIM_TAC HT_DRIVE_EXEC [1;2;3]);;

let HT_OUTER_JUMP = prove
 (`!pc. ensures x86
     (\s. bytes_loaded s (word pc) ht_drive_mc /\ read RIP s = word(pc+54))
     (\s. read RIP s = word(pc+15190))
     (MAYCHANGE [RIP] ,, MAYCHANGE [events])`,
  GEN_TAC THEN X86_SIM_TAC HT_DRIVE_EXEC [1]);;

let ht_outer_verdict = new_definition
 `ht_outer_verdict goal v (r:int64) <=>
     r = word 0 \/ r = word 1 /\ (?env. ALL2 ht_fp_fits (FST goal) env /\
        v = SOME (env,SND goal:term list#term))`;;

let ht_outer_result = new_definition
 `ht_outer_result pc stack keep goal v s <=>
    ht_drive_out pc stack (read RAX s) s /\ keep s /\ ht_outer_verdict goal v (read RAX s)`;;

let HT_OUTER_ZERO = prove
 (`!pc stack keep goal v s. ht_drive_out pc stack (word 0) s /\ keep s
    ==> ht_outer_result pc stack keep goal v s`,
  REWRITE_TAC[ht_outer_result;ht_drive_out;ht_outer_verdict] THEN SIMP_TAC[]);;

let HT_OUTER_RECORD = prove
 (`!bs c xs rest st g. ht_take_record bs = SOME(c,xs,rest) ==>
    (ht_outer_drain bs st = SOME g <=>
      ?st'. ht_opaque_advance (CONS (val c) (MAP val xs)) st = SOME st' /\
            ht_outer_drain rest st' = SOME g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[ht_outer_drain;HT_BIND] THEN
    DISCH_THEN(X_CHOOSE_THEN `lines:(num list)list` MP_TAC) THEN
    STRUCT_CASES_TAC (ISPEC `lines:(num list)list` list_CASES) THENL
     [REWRITE_TAC[HT_NO_LINES] THEN STRIP_TAC THEN
      UNDISCH_TAC `ht_take_record bs = SOME(c,xs,rest)` THEN
      ASM_REWRITE_TAC[HT_TAKE_RECORD;ht_take_line;option_DISTINCT];ALL_TAC] THEN
    REWRITE_TAC[HT_TAKE_LINES;ht_opaque_fold;HT_BIND] THEN STRIP_TAC THEN
    UNDISCH_TAC `ht_take_record bs = SOME(c,xs,rest)` THEN
    ASM_REWRITE_TAC[HT_TAKE_RECORD;option_INJ;PAIR_EQ] THEN
    STRIP_TAC THEN ASM_MESON_TAC[MAP];
    ASM_MESON_TAC[HT_OUTER_STEP]]);;
