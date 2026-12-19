(* The compact checker with the linked starter. Both call theorems
   begin at ht_startup and end at the caller's return address. *)
needs "../../proof/typed_assembly.ml";;
needs "../../proof/startup_entry.ml";;

let ht_start_layout = new_definition
 `ht_start_layout job a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl <=>
    ht_start_guard a bs pc stack layout ends pool lh ptr ws op root pins axs symbols nc vr vectors tybase tbl /\
    ht_task_layout job a bs ((pc+125)+114) stack layout (word_sub (word pc) (word 515))
       cells ends room limit pool arena count lb lc lh ids ptr ws
       (word_add (word_sub (word pc) (word 515)) (word 512)) op bijbase size root pins axs symbols nc vr vectors`;;

let HT_START_TASK_MACHINE = prove
 (`!job a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl.
    ht_start_layout job a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl
    ==> hoare x86
      (ht_start_entry job a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ds. ht_task_check job (MAP val bs) = SOME ds /\ ht_task_result job (MAP ht_translate ds)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_start_layout] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_START_THEN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HT_TASK_MACHINE THEN ASM_REWRITE_TAC[]);;

let HT_START_MACHINE = prove
 (`!a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl.
    ht_start_layout ht_fermat_task a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl
    ==> hoare x86
      (ht_start_entry ht_fermat_task a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ds. ht_flt_check (MAP val bs) = SOME ds /\ ht_pflt_result (MAP ht_translate ds)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_start_layout] THEN STRIP_TAC THEN
  MATCH_MP_TAC HT_START_THEN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (REWRITE_RULE[ht_typed_layout;ht_td_startup] HT_TYPED_MACHINE) THEN ASM_REWRITE_TAC[]);;

(* Check the complete linked .ht_start. The two tables are evaluated
   pointwise. The ind name, instruction list and already checked body
   must follow without padding or relocations. *)
let ht_check_start () =
  ht_check_typed "../typed.bin";
  ht_check_digits "../digits.bin"; ht_check_shorts "../short.bin";
  let ic = open_in_bin "../typed-start.image" in
  let check v = if input_byte ic <> v then failwith "starter image" in
  let same path =
    let source = open_in_bin path in
    for i = 1 to in_channel_length source do check (input_byte source) done;
    close_in source in
  if in_channel_length ic <> 515+125+25981 then failwith "starter length";
  same "../digits.bin"; same "../short.bin"; do_list check [105;110;100];
  do_list (check o dest_small_numeral o rand) (dest_list(rhs(concl ht_startup_mc)));
  same "../typed.bin"; close_in ic;;

(* The two library instances with the same linked initializer. *)
let ht_start_library_spec =
 `!a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl.
    ht_start_layout (ht_library_task g) a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl
    ==> hoare x86
      (ht_start_entry (ht_library_task g) a bs pc stack layout cells ends room limit pool arena count lb lc lh ids
       ra b x y ptr ws op bijbase size root pins axs symbols nc vr vectors tybase tbl)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ds. ht_full_check ht_flt_policy (MAP val bs) = SOME(ds,[],g) /\
                 ht_library_result t (MAP ht_translate ds)))`;;

let ht_start_library g t th =
  prove (vsubst [g,`g:term`;t,mk_var("t",type_of t)] ht_start_library_spec,
    REPEAT GEN_TAC THEN REWRITE_TAC[ht_start_layout] THEN STRIP_TAC THEN
    MATCH_MP_TAC HT_START_THEN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]);;

let HT_START_PRIME_MACHINE =
  ht_start_library `ht_prime_target` `ht_plain_prime` HT_PRIME_MACHINE;;
let HT_START_JORDAN_MACHINE =
  ht_start_library `ht_jordan_target` `ht_plain_jordan` HT_JORDAN_MACHINE;;
