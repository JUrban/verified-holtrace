(* holtrace-prune can retain an introduction while dropping its theorem.
   Only a pending declaration may be discarded, at the next inference
   or EOF. Keep the installation, including the checked subset witness.
   A discarded equation consumes no index in the theorem database. *)
needs "../proof/fermat_slice.ml";;
needs "../proof/cut_stream.ml";;

let ht_unpublish = new_recursive_definition ht_request_RECURSION
 `(ht_unpublish HIdle = HIdle) /\
  (ht_unpublish (HIntroduce d p) = HIdle) /\
  (ht_unpublish (HOrdinary r) = HOrdinary r) /\
  (ht_unpublish (HPostulate p) = HPostulate p)`;;

let ht_before_record = new_definition
 `ht_before_record line (ds,tys,tms,db,names,req) =
    (ds,tys,tms,db,names,if ht_kind line = 0 then ht_unpublish req else req)`;;

let ht_file_record = new_definition
 `ht_file_record policy line st =
    ht_full_record policy line (ht_before_record line st)`;;

let HT_BEFORE_RECORD = prove
 (`!grant line st. ht_full_live grant st ==> ht_full_live grant (ht_before_record line st)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_full_live;ht_before_record]);;

let HT_FILE_RECORD = prove
 (`!policy line st st'. ht_full_live policy st /\ ht_file_record policy line st = SOME st'
    ==> ht_full_live policy st'`,
  REWRITE_TAC[ht_file_record] THEN MESON_TAC[HT_FULL_RECORD;HT_BEFORE_RECORD]);;
