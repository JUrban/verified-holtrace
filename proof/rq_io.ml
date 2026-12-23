(* The physical table and input representations are common to both programs. *)
needs "../../proof/rq_abi.ml";;
needs "../../proof/rq_data.ml";;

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
