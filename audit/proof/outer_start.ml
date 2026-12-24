(* The record parser and the two extension calls use the driver in
   opaquedrive.o. The initial bytes and saved-register exit are shared. *)
needs "../outer-proof/drive_verify.ml";;
needs "../../proof/axiom_stream.ml";;
needs "../../proof/flex_plan.ml";;

let ht_ax_tail = new_definition
 `ht_ax_tail k xs more tail <=>
    if k = 88 then ht_take_record more = SOME(word 116,xs,tail) else tail = more`;;

let ht_ax_cursor = new_definition
 `ht_ax_cursor k (xs:byte list) (u:int64) =
    if k = 88 then word_add u (word(2 + LENGTH xs)) else u`;;

let ht_outer_drain = new_definition
 `ht_outer_drain allowed bs st =
    ht_bind (ht_lines (MAP val (bs:byte list)))
      (\ls. ht_bind (ht_ax_zip ls) (\rows. ht_ax_fold allowed rows st))`;;

let HT_OUTER_EMPTY = prove
 (`!allowed st. ht_outer_drain allowed [] st = ht_opaque_finish st`,
  REWRITE_TAC[ht_outer_drain;MAP;ht_lines;ht_bind;ht_ax_fold;ht_ax_zip]);;

let HT_OUTER_LINE = prove
 (`!bs c xs rest lines. ht_take_record bs = SOME(c,xs,rest) /\
    ht_lines (MAP val rest) = SOME lines ==>
    ht_lines (MAP val bs) = SOME(CONS (CONS (val c) (MAP val xs)) lines)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HT_TAKE_RECORD;HT_TAKE_LINES] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`CONS (c:byte) xs`;`rest:byte list`] THEN ASM_REWRITE_TAC[MAP]);;

let HT_OUTER_RECORD = prove
 (`!bs c xs more tail lines rows.
    ht_take_record bs = SOME(c,xs,more) /\ ht_ax_tail (val c) xs more tail /\
    ht_lines (MAP val tail) = SOME lines /\ ht_ax_zip lines = SOME rows ==>
    ?ls. ht_lines (MAP val bs) = SOME ls /\
         ht_ax_zip ls = SOME(CONS (CONS (val c) (MAP val xs)) rows)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_ax_tail] THEN COND_CASES_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `ht_lines (MAP val (more:byte list)) = SOME(CONS (CONS 116 (MAP val (xs:byte list))) lines)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`more:byte list`;`word 116:byte`;`xs:byte list`;`tail:byte list`;
        `lines:(num list)list`] HT_OUTER_LINE) THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    EXISTS_TAC `CONS (CONS (val (c:byte)) (MAP val (xs:byte list))) (CONS (CONS 116 (MAP val xs)) lines)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC HT_OUTER_LINE THEN EXISTS_TAC `more:byte list` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[HT_AX_PAIR;ht_bind]];
    EXISTS_TAC `CONS (CONS (val (c:byte)) (MAP val (xs:byte list))) lines` THEN
    CONJ_TAC THENL [MATCH_MP_TAC HT_OUTER_LINE THEN EXISTS_TAC `tail:byte list` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[HT_AX_ORDINARY;NOT_CONS_NIL;HD;ht_bind]]]);;

let HT_OUTER_STEP = prove
 (`!allowed bs c xs more tail st st' g.
    ht_take_record bs = SOME(c,xs,more) /\ ht_ax_tail (val c) xs more tail /\
    ht_ax_step allowed (CONS (val c) (MAP val xs)) st = SOME st' /\
    ht_outer_drain allowed tail st' = SOME g ==>
    ht_outer_drain allowed bs st = SOME g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_outer_drain;HT_BIND] THEN STRIP_TAC THEN
  FIRST_ASSUM (fun h -> FIRST_ASSUM (fun i -> FIRST_ASSUM (fun j -> FIRST_ASSUM (fun k ->
    STRIP_ASSUME_TAC(MATCH_MP HT_OUTER_RECORD (CONJ h (CONJ i (CONJ j k)))))))) THEN
  EXISTS_TAC `ls:(num list)list` THEN CONJ_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  EXISTS_TAC `CONS (CONS (val (c:byte)) (MAP val (xs:byte list))) (x':(num list)list)` THEN
  ASM_REWRITE_TAC[ht_ax_fold;ht_bind]);;

let ht_outer_stream = new_definition
 `ht_outer_stream allowed bs = ht_bind (ht_strip ht_magic bs)
    (\rest. ht_outer_drain allowed rest ht_opaque_initial)`;;

let HT_OUTER_STREAM = prove
 (`!allowed bs. ht_outer_stream allowed bs = ht_ax_check allowed (MAP val bs)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC (MESON[cases "option"]
    `(!goal:(string#term)list#term list#term. (w = SOME goal <=> z = SOME goal)) ==> w = z`) THEN
  SIMP_TAC[ht_outer_stream;ht_outer_drain;ht_ax_check;HT_BIND;HT_STRIP;HT_HEADER_BODY] THEN MESON_TAC[]);;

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
