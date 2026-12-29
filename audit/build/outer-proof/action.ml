(* The shared claim scan sees a read-only comparison with five
   arguments and one of two fully verified implementations. *)
needs "../outer-proof/treturn.ml";;

let ht_action_INDUCT,ht_action_RECURSION = define_type
 "ht_action = HActS int64 (num->term->bool) (num->type->bool) ((term#term)list)
            | HActT int64 int64 (num->term->bool) (num->type->bool)
                    (num->string->bool) ((type#type)list)";;

let ht_act_image = new_recursive_definition ht_action_RECURSION
 `(ht_act_image (HActS masks named types il) = ht_lreplace (ht_simage il)) /\
  (ht_act_image (HActT wire tb named types names tys) = ht_linst tys)`;;

let ht_act_extra = new_recursive_definition ht_action_RECURSION
 `(ht_act_extra (HActS masks named types il) = masks) /\
  (ht_act_extra (HActT wire tb named types names tys) = wire)`;;

let ht_act_param = new_recursive_definition ht_action_RECURSION
 `(ht_act_param (HActS masks named types il) =
     (word_zx (ht_smask (ht_named_id named) il):int64)) /\
  (ht_act_param (HActT wire tb named types names tys) = tb)`;;

let ht_act_count = new_recursive_definition ht_action_RECURSION
 `(ht_act_count (HActS masks named types il) = LENGTH il) /\
  (ht_act_count (HActT wire tb named types names tys) = LENGTH tys)`;;

let ht_act_size = new_recursive_definition ht_action_RECURSION
 `(ht_act_size (HActS masks named types il) = 254) /\
  (ht_act_size (HActT wire tb named types names tys) = 616)`;;

let ht_act_ok = new_recursive_definition ht_action_RECURSION
 `(ht_act_ok (HActS masks named types il) (nodes:num->ht_local->bool) <=>
      ht_codes nodes /\ ht_codes types /\ LENGTH il < 2 EXP 64) /\
  (ht_act_ok (HActT wire tb named types names tys) nodes <=>
      ht_codes names /\ ht_codes types /\ LENGTH tys < 2 EXP 64)`;;

let ht_act_reads = new_recursive_definition ht_action_RECURSION
 `(ht_act_reads (HActS masks named types il) pc base nodes p s <=>
     ht_sm_reads pc base masks nodes named types p il s) /\
  (ht_act_reads (HActT wire tb named types names tys) pc base nodes p s <=>
     ht_tm_reads pc base wire tb nodes named types names p tys s)`;;

let ht_act_site = new_definition
 `ht_act_site pc base nodes p act w s <=>
    nonoverlapping (word pc,ht_act_size act) (w,3145728) /\ ht_act_ok act nodes /\
    !t. ht_protected [(w,3145728)] s t ==> ht_act_reads act pc base nodes p t`;;

let ht_act_match_spec =
 `!pc base nodes p act w stack ra a b l r.
    w = ht_visit_area stack /\ nodes (val a) l /\ nodes (val b) r ==>
    ensures x86
     (\s. ht_act_site pc base nodes p act w s /\
          read RIP s = word pc /\ read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          read RDI s = base /\ read RSI s = ht_act_extra act /\ read RDX s = p /\
          read RCX s = word(ht_act_count act) /\ read R8 s = ht_act_param act /\
          read R9 s = a /\ read R10 s = b)
     (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
          (read RAX s = word 0 \/ read RAX s = word 1 /\ ht_act_image act l = r))
     (ht_sm_post stack)`;;

let HT_ACT_MATCH = prove
 (ht_act_match_spec,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `act:ht_action` (cases "ht_action")) THEN
  REWRITE_TAC[ht_act_site;ht_act_ok;ht_act_extra;ht_act_param;ht_act_count;
              ht_act_image;ht_act_reads;ht_act_size;GSYM CONJ_ASSOC] THENL
   [MATCH_ACCEPT_TAC (REWRITE_RULE[ht_sm_site;GSYM CONJ_ASSOC] HT_SMATCH_SUBROUTINE);
    MATCH_ACCEPT_TAC (REWRITE_RULE[ht_tm_site;GSYM CONJ_ASSOC] HT_TMATCH_SUBROUTINE)]);;
