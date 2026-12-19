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
  ht_interpreted_return HT_START_MACHINE);;
