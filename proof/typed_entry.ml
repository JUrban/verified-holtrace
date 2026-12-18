(* The caller proposes names, with no uniqueness premise. The manifest
   supplies the namespace invariant before the driver can consume input. *)
needs "../../proof/typed_verify.ml";;
needs "../../proof/manifest_return.ml";;
needs "../../proof/subset_names.ml";;

let ht_td_entry = new_definition
 `ht_td_entry a bs pc stack ra b x y ctx root pins s <=>
    bytes_loaded s (word pc) (ht_typed_program ht_ten_tail) /\
    read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
    read RBX s = b /\ read R12 s = x /\ read R13 s = y /\
    read RDI s = a /\ read RSI s = word(LENGTH bs) /\ read RDX s = ctx /\ ht_input s a bs /\
    read (memory :> bytes64 (word_add ctx (word 376))) s = root /\
    read (memory :> bytes64 (word_add ctx (word 384))) s = word(LENGTH pins) /\
    ht_pins root pins s`;;

let HT_TD_PREFIX = prove
 (`!pc s. bytes_loaded s (word pc) (ht_typed_program ht_ten_tail) ==>
    bytes_loaded s (word pc) ht_manifest_mc /\
    bytes_loaded s (word(pc+114)) ht_typeddrive_mc`,
  REWRITE_TAC[HT_TYPED_BYTES;ht_typed_base;bytes_loaded_append] THEN SIMP_TAC[]);;

let HT_TD_PASS = prove
 (`!a bs pc stack ra b x y ctx root pins s t.
    ht_td_entry a bs pc stack ra b x y ctx root pins s /\
    read RIP t = word(pc+114) /\ read RSP t = stack /\ ht_mf_preserved s t ==>
    ht_td_begin a bs (pc+114) stack ra b x y ctx t`,
  REWRITE_TAC[ht_td_entry;ht_mf_preserved;ht_claim_regs] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_PREFIX) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[bytes_loaded;ht_input;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_td_begin;bytes_loaded;ht_input;READ_COMPONENT_COMPOSE]);;

let ht_td_boot = new_definition
 `ht_td_boot a bs stack ra b x y pins state_ok s <=>
    !body u. bs = APPEND ht_magic body /\
             ht_names_ready [] (MAP SND (MAP FST pins)) /\
             ht_protected [(word_sub stack (word 32),32)] s u /\ ht_drive_saved stack ra b x y u
        ==> state_ok (word_add a (word 11)) body ht_full_initial u`;;

let ht_td_entry_spec =
 `!a bs pc stack ra b x y ctx root pins state_ok.
    LENGTH pins < 2 EXP 64 /\ ALL ht_pin_bounds pins /\
    ht_drive_storage a bs (pc+114) stack /\
    ht_td_contract ht_flt_policy (pc+114) (word_sub stack (word 24)) ctx state_ok
                      (ht_drive_saved stack ra b x y) ht_td_fermat
    ==> hoare x86
      (\s. ht_td_entry a bs pc stack ra b x y ctx root pins s /\
           ht_td_boot a bs stack ra b x y pins state_ok s)
      (\s. ht_drive_return stack ra b x y (read RAX s) s /\
           (read RAX s = word 0 \/ read RAX s = word 1 /\
            ?ds. ht_flt_check (MAP val bs) = SOME ds /\ ht_pflt_result (MAP ht_translate ds)))`;;

let HT_TD_ENTRY = prove
 (ht_td_entry_spec,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hoare] THEN
  X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_td_entry]) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_PREFIX) THEN
  MP_TAC(INST [`root:int64`,`p:int64`] (SPEC_ALL HT_MANIFEST)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN HT_CHAIN_TAC] THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `t:x86state` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC (CONJUNCT1(SPEC_ALL eventually_RULES)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ht_mf_preserved;ht_claim_regs]) THEN ASM_REWRITE_TAC[ht_drive_return];
    ALL_TAC] THEN
  MP_TAC(INST [`pc+114`,`pc:num`] (SPEC_ALL HT_TD_FERMAT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[hoare]] THEN
  DISCH_THEN(MATCH_MP_TAC o SPEC `t:x86state`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_TD_PASS THEN MAP_EVERY EXISTS_TAC
      [`root:int64`;`pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`;`s:x86state`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_INIT_PROTECTED) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_NAMES_BEGIN) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ht_mf_preserved]) THEN
  FIRST_ASSUM (MATCH_MP_TAC o GEN_REWRITE_RULE I [ht_td_boot]) THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_protected;READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ht_protected;READ_COMPONENT_COMPOSE] THEN
  FIRST_ASSUM (fun h -> ACCEPT_TAC (REWRITE_RULE[ASSUME `read memory t = read memory s`] h)));;
