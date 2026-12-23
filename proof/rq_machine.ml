(* The instruction table is part of the fixed program. The only other
   data supplied by the caller are the raw files and resource bounds.
   No decoded task, pin list, suffix or validator hypothesis is needed. *)
needs "../../proof/rq_program.ml";;
needs "../../proof/rq_abi.ml";;
needs "../../proof/request_theorems.ml";;

let rq_decode_row = new_definition
 `rq_decode_row t (m:int64->byte) i =
   (val(read (bytes16 (word_add t (word(8*i)))) m),
    val(read (bytes16 (word_add t (word(8*i+2)))) m),
    val(read (bytes16 (word_add t (word(8*i+4)))) m))`;;

let RQ_DECODE_TABLE = prove
 (`!t m. rq_table (rq_decode_row t m) t m`,
  REWRITE_TAC[rq_table;rq_decode_row;rq_row;WORD_VAL] THEN
  MESON_TAC[REWRITE_RULE[DIMINDEX_16;ARITH] (ISPEC `v:int16` VAL_BOUND)]);;

let RQ_BYTES_IMAGE = prove
 (`!gs. rq_bytes gs = rq_list RQAtom (MAP val gs)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[rq_bytes;rq_list;MAP]);;

let RQ_FILES_IMAGE = prove
 (`!files. rq_files files = rq_list (rq_list RQAtom) (MAP (MAP val) files)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[rq_files;rq_list;MAP;RQ_BYTES_IMAGE]);;

let RQ_ACCEPT = prove
 (`!c n gs files a b. rq_image c /\
    rq_runs c n 6 (rq_initial gs files) (RQPair (RQAtom a) b)
    ==> ht_check_requests (MAP val gs) (MAP (MAP val) files) = SOME a`,
  REWRITE_TAC[rq_initial;RQ_BYTES_IMAGE;RQ_FILES_IMAGE] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RQ_PROGRAM) THEN
  SPEC_TAC (`ht_check_requests (MAP val (gs:byte list))
               (MAP (MAP val) (files:(byte list)list))`,`r:num option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[rq_option;RQ_DATA_DISTINCT;RQ_DATA_INJ;option_INJ] THEN MESON_TAC[]);;

let ht_request_call = new_definition
 `ht_request_call pc r l d t f n gs files s <=>
    rq_native_entry pc r l d t f n gs files s /\
    rq_image (rq_decode_row (word t) (read memory s))`;;

let HT_REQUESTS_MACHINE = prove
 (`!pc r l d t f n gs files.
    ensures x86
      (ht_request_call pc r l d t f n gs files)
      (\s. read RAX s = word 0 \/
           ?a. val(read RAX s) = a+1 /\
               ht_check_requests (MAP val gs) (MAP (MAP val) files) = SOME a)
      (rq_restored r l d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures;ht_request_call] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  MP_TAC (SPECL [`pc:num`;`r:num`;`l:num`;`d:num`;`t:num`;`f:num`;`n:num`;
      `gs:byte list`;`files:(byte list)list`;`rq_decode_row (word t) (read memory s)`;
      `s:x86state`;
      `\v:int64. v = word 0 \/ ?a. val v = a+1 /\
               ht_check_requests (MAP val (gs:byte list)) (MAP (MAP val) (files:(byte list)list)) =
               SOME a`] RQ_NATIVE_CALL) THEN
  ASM_REWRITE_TAC[RQ_DECODE_TABLE] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISJ2_TAC THEN EXISTS_TAC `a:num` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RQ_VAL THEN ASM_ARITH_TAC;
    MATCH_MP_TAC RQ_ACCEPT THEN MAP_EVERY EXISTS_TAC
      [`rq_decode_row (word t) (read memory s)`;`n:num`;`b:rq_data`] THEN
    ASM_REWRITE_TAC[]]);;

(* Audit-facing consequence for one or more proof files. Both the number
   and the statements are interpreted from positions in the goals bytes. *)
let ht_requests_proved = new_definition
 `ht_requests_proved gs count <=>
    ht_request_positions gs HAS_SIZE count /\
    ?src ds. ht_same_language gs count src ds /\
             ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
             (!p. ht_nonstandard gs p ==>
                  ht_in_language (ht_shared src ds) p /\
                  ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                              (MAP ht_translate ds) {} (ht_to_view p))`;;

let HT_REQUESTS_SOUND = prove
 (`!pc r l d t f n gs files.
    ensures x86
      (ht_request_call pc r l d t f n gs files)
      (\s. read RAX s = word 0 \/
           ht_requests_proved (MAP val gs) (val(read RAX s) - 1))
      (rq_restored r l d)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `\s. read RAX s = word 0 \/
           ?a. val(read RAX s) = a+1 /\
               ht_check_requests (MAP val (gs:byte list))
                (MAP (MAP val) (files:(byte list)list)) = SOME a` THEN
  REWRITE_TAC[HT_REQUESTS_MACHINE] THEN GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
    (X_CHOOSE_THEN `a:num` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))) THEN
  REWRITE_TAC[ADD_SUB;ht_requests_proved] THEN MESON_TAC[HT_REQUEST_COUNT;HT_CHECK_REQUESTS]);;

let HT_GOALS_MACHINE = prove
 (`!pc r l d t f n gs bs.
    ensures x86
      (ht_request_call pc r l d t f n gs [bs])
      (\s. read RAX s = word 0 \/
           ht_requests_proved (MAP val gs) (val(read RAX s) - 1))
      (rq_restored r l d)`,
  REWRITE_TAC[HT_REQUESTS_SOUND]);;

(* This version records the role of the supplied proofs as well. Each
   request has an actual empty-hypothesis witness in the proof series. *)
let ht_requests_witnessed = new_definition
 `ht_requests_witnessed gs files count <=>
    ht_request_positions gs HAS_SIZE count /\
    ?src ds. ht_same_language gs count src ds /\
             ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
             (!h p. ht_series_claim src files [] [] (h,p) ==>
                ht_pderives (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds)
                            (IMAGE ht_to_view (set_of_list h)) (ht_to_view p)) /\
             (!p. ht_nonstandard gs p ==>
                  (?q. ht_series_claim src files [] [] ([],q) /\ ht_discharge p q) /\
                  ht_in_language (ht_shared src ds) p /\
                  ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                              (MAP ht_translate ds) {} (ht_to_view p))`;;

let HT_REQUESTS_MACHINE_HISTORY = prove
 (`!pc r l d t f n gs files.
    ensures x86
      (ht_request_call pc r l d t f n gs files)
      (\s. read RAX s = word 0 \/
           ht_requests_witnessed (MAP val gs) (MAP (MAP val) files) (val(read RAX s) - 1))
      (rq_restored r l d)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `\s. read RAX s = word 0 \/
           ?a. val(read RAX s) = a+1 /\
               ht_check_requests (MAP val (gs:byte list))
                (MAP (MAP val) (files:(byte list)list)) = SOME a` THEN
  REWRITE_TAC[HT_REQUESTS_MACHINE] THEN GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
    (X_CHOOSE_THEN `a:num` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))) THEN
  REWRITE_TAC[ADD_SUB;ht_requests_witnessed] THEN
  DISCH_THEN (fun th -> DISJ2_TAC THEN ACCEPT_TAC
    (CONJ (MATCH_MP HT_REQUEST_COUNT th) (MATCH_MP HT_CHECK_REQUEST_HISTORY th))));;
