(* The byte-level acceptance flag uses no external theorem, digest or
   preloaded history. All auxiliaries must be introduced by this file. *)
needs "../proof/full_stream.ml";;
needs "../proof/fermat_slice.ml";;

let ht_flt_check = new_definition
 `ht_flt_check bs =
    ht_bind (ht_full_check ht_flt_policy bs)
      (\r. if SND r = ([],ht_flt_goal) /\ ALL (\d. MEM d (FST r)) ht_flt_plan
           then SOME(FST r) else NONE)`;;

let HT_FLT_CHECK_SOUND = prove
 (`!bs ds. ht_flt_check bs = SOME ds ==>
    ht_full_check ht_flt_policy bs = SOME(ds,[],ht_flt_goal) /\
    ht_flt_context ds /\ ht_xproof ht_flt_policy ds [] ht_flt_goal`,
  REWRITE_TAC[ht_flt_check;HT_BIND;HT_OPTION_GUARD;EXISTS_PAIR_THM;
    option_INJ;PAIR_EQ;ht_flt_context;ht_retains;GSYM ALL_MEM] THEN
  MESON_TAC[HT_FULL_SOUND]);;
