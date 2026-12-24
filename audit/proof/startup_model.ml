(* The complete call with the compact checker and linked starter. *)
needs "../../proof/startup_machine.ml";;
needs "../../proof/typed_model.ml";;

let HT_START_MODEL_MACHINE = prove
 (`!a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl.
    ht_start_layout ht_fermat_task a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl
    ==> hoare x86
      (ht_start_entry ht_fermat_task a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ds. ht_flt_check (MAP val bs) = SOME ds /\ ht_pflt_result (MAP ht_translate ds) /\
                 (!(u:ht_cosmos) i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i ==>
                                    ht_flt_interpreted u i (MAP ht_translate ds))))`,
  ht_model_return HT_PFLT_INTERPRETED HT_START_MACHINE);;

let HT_START_ARITH_MACHINE = prove
 (`!a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl.
    ht_start_layout ht_fermat_task a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl
    ==> hoare x86
      (ht_start_entry ht_fermat_task a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ds. ht_flt_check (MAP val bs) = SOME ds /\ ht_pflt_result (MAP ht_translate ds) /\
                 (!(u:ht_cosmos) i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i ==>
                      (!n x y z:num.
                         3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
                         ==> ~(x EXP n + y EXP n = z EXP n)))))`,
  ht_model_return HT_FLT_CHECK_ARITH HT_START_MACHINE);;

needs "../../proof/near_probe.ml";;
needs "../../proof/mask_emit.ml";;
needs "../outer-proof/mask_verify.ml";;
