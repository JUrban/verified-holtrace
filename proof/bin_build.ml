(* The complete 682-byte building coroutine. The service clause is
   the remaining work of the caller: check a requested comparison or
   reject. It is not permissible to feed back an unchecked answer.
   All the other premises are about the initial state, layout and the
   desired postcondition on failure or on a finished instance. *)
needs "../../proof/bin_build_return.ml";;

let HT_BB_LINK = prove
 (`!pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var ws e E.
    ht_bb_space pc stack nodes nt ctx ctl work /\ ht_bin_leaves leaf /\
    E = ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
          (ht_bb_caller stack nodes nt ctx ctl work ws e)
    ==> ?K D. ht_bb_link pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit
                         leaf var ws e K D E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ht_bb_link;ht_bb_env] THEN
  EXISTS_TAC `ht_bb_inner pc stack ra nodes nt ctx ctl work ws e` THEN
  ASM_SIMP_TAC[EXISTS_REFL;HT_BB_CONTEXT]);;

let HT_BIN_BUILD = prove
 (`!pc stack ra nodes nt ctx ctl work refs hints st mask es bits table limit leaf var ws e E
     n p g b i s goal.
    ht_bb_space pc stack nodes nt ctx ctl work /\ ht_bin_leaves leaf /\ ht_bb_atomic leaf /\
    E = ht_bb_hold nodes nt ctx ctl work refs hints st mask es bits table limit leaf var
          (ht_bb_caller stack nodes nt ctx ctl work ws e) /\
    ht_bin_live 1 n p i /\ E n p g b [] s /\ ht_bb_entry pc stack ra nodes nt ctx ctl work i s /\
    ht_bb_service pc stack ra nodes nt ctx ctl work E bits mask goal /\
    ht_bb_rejected stack ra nodes nt ctx ctl work ws e goal /\
    ht_bb_built stack ra E es bits mask n p g b i goal
    ==> eventually x86 goal s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (SPEC_ALL HT_BB_LINK) THEN
  ANTS_TAC THENL [ht_mt_done_tac;STRIP_TAC] THEN
  ht_bb_link_use HT_BB_EXECUTE (ht_bb_np @ ht_bb_gb @ [`i:int32`] @ ht_mt_end));;
