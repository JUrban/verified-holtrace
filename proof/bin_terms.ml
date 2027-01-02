(* The physical node and type fields used by the binary checker. *)
needs "../../proof/bin_apply.ml";;
if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;
needs "../../proof/fast_rules.ml";;

(* The bit assignment is static, but need not be injective. The filter
   may overapproximate the set of free user variables. *)
let ht_bin_filter = new_definition
 `ht_bin_filter bits t (w:int64) <=>
    !x a. ht_view_free (ht_user x) a (ht_plain_view t) ==> bit (bits x a) w`;;

let ht_bin_term = new_definition
 `ht_bin_term es bits (ty:int32->ht_plain_type) t k flags <=>
    ht_pgood es t (ty k) /\ ht_bin_filter bits t flags`;;

let ht_bin_type_row = new_definition
 `ht_bin_type_row (ty:int32->ht_plain_type) k (op:int32) a b <=>
    op = word 4 ==> ty k = HFunT (ty a) (ty b)`;;

let HT_BIN_APP = prove
 (`!es bits ty f t tx ty' op a b fx fy.
     ht_bin_term es bits ty f tx fx /\ ht_bin_term es bits ty t ty' fy /\
     ht_bin_type_row ty tx op a b /\ op = word 4 /\ a = ty'
     ==> ht_bin_term es bits ty (HAppM f t) b (word_or fx fy)`,
  REWRITE_TAC[ht_bin_term;ht_bin_filter;ht_bin_type_row;ht_pgood;ht_plain_good;
              ht_plain_language;ht_view_free;ht_plain_view;BIT_WORD_OR_ALT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[ht_plain_has_type_RULES];ASM_MESON_TAC[]]);;

let ht_bin_node = new_definition
 `ht_bin_node nodes nt i (u:int32) (v:int32) (k:int32) (flags:int64) (s:x86state) <=>
    read (memory :> bytes32 (ht_bin_slot nodes i 0)) s = u /\
    read (memory :> bytes32 (ht_bin_slot nodes i 4)) s = v /\
    read (memory :> bytes64 (ht_bin_slot nodes i 8)) s = flags /\
    read (memory :> bytes32 (ht_bin_index nt i)) s = k`;;

let HT_BIN_APPLY = prove
 (`!pc stack ra nodes nt types x y z tx ty op a b fx fy es bits table f t.
    nonoverlapping (ht_bin_index nt z,4) (ht_bin_slot nodes z 0,16) /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_bin_apply_mc);(stack,8)]
      [(ht_bin_index nt z,4);(ht_bin_slot nodes z 0,16)] /\
    ht_bin_term es bits table f tx fx /\ ht_bin_term es bits table t ty fy /\
    ht_bin_type_row table tx op a b
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_bin_apply_mc /\
          read RIP s = word pc /\ read RSP s = stack /\
          read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [nodes;nt;types;word_zx x;word_zx y;word_zx z] s /\
          read (memory :> bytes32 (ht_bin_index nt x)) s = tx /\
          read (memory :> bytes32 (ht_bin_index nt y)) s = ty /\
          read (memory :> bytes32 (ht_bin_slot types tx 0)) s = op /\
          read (memory :> bytes32 (ht_bin_slot types tx 8)) s = a /\
          read (memory :> bytes32 (ht_bin_slot types tx 12)) s = b /\
          read (memory :> bytes64 (ht_bin_slot nodes x 8)) s = fx /\
          read (memory :> bytes64 (ht_bin_slot nodes y 8)) s = fy)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (if op = word 4 /\ a = ty then
             read RAX s = word 1 /\
             ht_bin_node nodes nt z (word_or x (word 0x60000000)) y b (word_or fx fy) s /\
             ht_bin_term es bits table (HAppM f t) b (word_or fx fy)
           else read RAX s = word 0))
     (MAYCHANGE [RIP;RSP;RAX;RCX;RDX;R9;R10;R11] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes32 (ht_bin_index nt z)] ,,
      MAYCHANGE [memory :> bytes (ht_bin_slot nodes z 0,16)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_POSTCONDITION_TAC
    `\s:x86state. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (if op:int32 = word 4 /\ (a:int32) = ty then
             read RAX s = word 1 /\
             read (memory :> bytes32 (ht_bin_index nt z)) s = b /\
             read (memory :> bytes32 (ht_bin_slot nodes z 0)) s = word_or x (word 0x60000000) /\
             read (memory :> bytes32 (ht_bin_slot nodes z 4)) s = y /\
             read (memory :> bytes64 (ht_bin_slot nodes z 8)) s = word_or fx fy
           else read RAX s = word 0)` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ht_bin_node] THEN COND_CASES_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[HT_BIN_APP];
    MATCH_MP_TAC HT_BIN_APPLY_RAW THEN ASM_REWRITE_TAC[]]);;
