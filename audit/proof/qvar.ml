(* The payload prefix through the type slot fetch is identical. The
   last call now interns the nonempty suffix and one namespace byte. *)
needs "../../proof/variable.ml";;
needs "../../proof/qualify.ml";;

let ht_qvar_mc = define_assert_from_elf "ht_qvar_mc" "../qvar.o"
 (map (dest_small_numeral o rand)
   (fst(chop_list 571 (dest_list(rhs(concl ht_variable_mc)))) @
    dest_list(rhs(concl ht_qualify_mc))));;

let HT_QVAR_EXEC = X86_MK_EXEC_RULE ht_qvar_mc;;

let ht_qvar_post = new_definition
 `ht_qvar_post prefix names types nodes us vs (ns:int64 list) (ts:int64 list) (bs:byte list) nb nc nh mb slots cap base heads s <=>
   (read RAX s = word 0 /\
     (ht_read_tmline us vs (CONS 100 (MAP val bs)) = NONE \/ nc < LENGTH ns + LENGTH bs + 1)) \/
   (?names' ns' text ty.
       ht_read_tmline us vs (CONS 100 (MAP val bs)) = SOME(Var text ty) /\
       ht_dictionary (ht_hash nc) nc nb nh (2 EXP 28) ns' s /\
       ht_graph ht_namekey names' ns' /\ (!i x. names i x ==> names' i x) /\
       LENGTH ns' = val(read R11 s) /\
       ht_emit_post names' types nodes vs ts
          (SOME(Var (CONS (ht_char(val(prefix:byte))) text) ty)) mb slots cap base heads s)`;;

let ht_qvar_spec =
 `!prefix names types nodes us vs ns ks ts bs a tbl tb tys nb nc nh mb tms slots base cap heads pc stack ra.
    ht_graph ht_namekey names ns /\ ht_graph (ht_tykey names) types ks /\
    ht_dag names types nodes ts /\
    ht_entries (ht_type_slot types) us tys /\ ht_entries (ht_reference types nodes) vs tms /\
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH ks < 2 EXP 31 /\ LENGTH tys <= 2 EXP 61 /\
    LENGTH ns <= nc /\ nc < 2 EXP 31 /\ LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    LENGTH tms <= slots /\ slots <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 48),48))
      [(word pc,LENGTH ht_qvar_mc);(a,LENGTH bs);(tbl,512);(tb,8*LENGTH tys)] /\
    nonoverlapping (nb,16*nc) (nh,8*(2 EXP 28)) /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 28)) /\
    ALL (nonoverlapping (mb,8*slots)) [(base,16*cap);(heads,8*(2 EXP 28))] /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_qvar_mc);(word_sub stack (word 48),144)]
      [(nb,16*nc);(nh,8*(2 EXP 28));(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)] /\
    ALLPAIRS nonoverlapping [(nb,16*nc);(nh,8*(2 EXP 28))]
      [(a,LENGTH bs);(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_qvar_mc /\
           read RIP s = word pc /\ read RSP s = stack /\
           read (memory :> bytes64 stack) s = ra /\
           read (memory :> bytes64 (word_add stack (word 8))) s = mb /\
           read (memory :> bytes64 (word_add stack (word 16))) s = word(LENGTH tms) /\
           read (memory :> bytes64 (word_add stack (word 24))) s = word slots /\
           read (memory :> bytes64 (word_add stack (word 32))) s = base /\
           read (memory :> bytes64 (word_add stack (word 40))) s = word(LENGTH ts) /\
           read (memory :> bytes64 (word_add stack (word 48))) s = word cap /\
           read (memory :> bytes64 (word_add stack (word 56))) s = heads /\
           read (memory :> bytes64 (word_add stack (word 64))) s = nb /\
           read (memory :> bytes64 (word_add stack (word 72))) s = word(LENGTH ns) /\
           read (memory :> bytes64 (word_add stack (word 80))) s = word nc /\
           read (memory :> bytes64 (word_add stack (word 88))) s = nh /\
           read R14 s = word(val(prefix:byte)) /\
           C_ARGUMENTS [a;word(LENGTH bs);tbl;word(LENGTH tys);tb] s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena tb tys s /\
           ht_storage (ht_hash nc) ns nb s /\ ht_heads (ht_hash nc) ns nh (2 EXP 28) s /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s /\
           ht_arena mb tms s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           ht_qvar_post prefix names types nodes us vs ns ts bs nb nc nh mb slots cap base heads s)
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_sub stack (word 8));
                  memory :> bytes64 (word_sub stack (word 16));
                  memory :> bytes64 (word_sub stack (word 24));
                  memory :> bytes64 (word_sub stack (word 32));
                  memory :> bytes64 (word_sub stack (word 40));
                  memory :> bytes64 (word_sub stack (word 48))] ,,
       MAYCHANGE [memory :> bytes(nb,16*nc);memory :> bytes(nh,8*(2 EXP 28));
                  memory :> bytes(base,16*cap);memory :> bytes(heads,8*(2 EXP 28));
                  memory :> bytes(mb,8*slots)])`;;

let HT_QVAR = ht_run_variable ht_qvar_spec ht_qvar_mc HT_QVAR_EXEC ht_qvar_post
  ht_qualify_mc HT_QUALIFY_CONTRACT [`prefix:byte`]
  `ht_qualified names (ns:int64 list) prefix (zs:byte list) nc nb nh s16`
  ht_qualified `CONS (ht_char(val(prefix:byte))) text`;;
