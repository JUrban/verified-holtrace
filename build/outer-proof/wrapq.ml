(* The c and d payloads have identical framing for a non-primitive
   symbol. The caller must additionally validate the c type instance. *)
needs "../outer-proof/wrapd.ml";;
needs "../../proof/qvar.ml";;

let ht_wrapq_mc = define_assert_from_elf "ht_wrapq_mc" "../wrapq.o"
 (map (dest_small_numeral o rand)
   (fst(chop_list 115 (dest_list(rhs(concl ht_wrapd_mc)))) @
    dest_list(rhs(concl ht_qvar_mc))));;

let HT_WRAPQ_EXEC = X86_MK_EXEC_RULE ht_wrapq_mc;;

let ht_read_qualified = new_definition
 `ht_read_qualified prefix us vs args =
    ht_bind (ht_read_tmline us vs (CONS 100 args))
      (\t. ht_bind (ht_var t)
        (\p. SOME(Var (CONS (ht_char(val(prefix:byte))) (FST p)) (SND p))))`;;

let ht_wrapq_spec =
 `!prefix names types nodes us vs ns ks ts bs a tbl tb tys nb nc nh mb tms slots base cap heads ctx pc stack ra.
    ht_graph ht_namekey names ns /\ ht_graph (ht_tykey names) types ks /\
    ht_dag names types nodes ts /\
    ht_entries (ht_type_slot types) us tys /\ ht_entries (ht_reference types nodes) vs tms /\
    LENGTH bs < 2 EXP 64 - 1 /\ LENGTH ks < 2 EXP 31 /\ LENGTH tys <= 2 EXP 61 /\
    LENGTH ns <= nc /\ nc < 2 EXP 31 /\ LENGTH ts <= cap /\ cap < 2 EXP 31 /\
    LENGTH tms <= slots /\ slots <= 2 EXP 61 /\
    ALL (nonoverlapping (word_sub stack (word 144),144))
      [(word pc,LENGTH ht_wrapq_mc);(a,LENGTH bs);(tbl,512);(tb,8*LENGTH tys);(ctx,152)] /\
    nonoverlapping (nb,16*nc) (nh,8*(2 EXP 28)) /\
    nonoverlapping (base,16*cap) (heads,8*(2 EXP 28)) /\
    ALL (nonoverlapping (mb,8*slots)) [(base,16*cap);(heads,8*(2 EXP 28))] /\
    ALLPAIRS nonoverlapping [(word pc,LENGTH ht_wrapq_mc);(word_sub stack (word 144),152)]
      [(nb,16*nc);(nh,8*(2 EXP 28));(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots);(ctx,152)] /\
    ALLPAIRS nonoverlapping [(nb,16*nc);(nh,8*(2 EXP 28))]
      [(a,LENGTH bs);(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)] /\
    ALL (nonoverlapping (ctx,152))
      [(nb,16*nc);(nh,8*(2 EXP 28));(base,16*cap);(heads,8*(2 EXP 28));(mb,8*slots)]
    ==> ensures x86
      (\s. bytes_loaded s (word pc) ht_wrapq_mc /\
           read RIP s = word pc /\ read RSP s = stack /\ read RBX s = ctx /\
           read (memory :> bytes64 stack) s = ra /\
           read R14 s = word(val(prefix:byte)) /\
           C_ARGUMENTS [a;word(LENGTH bs)] s /\
           read (memory :> bytes64 (word_add ctx (word 144))) s = tbl /\
           read (memory :> bytes64 (word_add ctx (word 104))) s = word(LENGTH tys) /\
           read (memory :> bytes64 (word_add ctx (word 96))) s = tb /\
           ht_name_fields ctx nb nc nh (LENGTH ns) s /\
           ht_term_fields ctx base cap heads mb slots (LENGTH ts) (LENGTH tms) s /\
           ht_input s a bs /\ ht_digits tbl s /\ ht_shorts tbl s /\ ht_arena tb tys s /\
           ht_storage (ht_hash nc) ns nb s /\ ht_heads (ht_hash nc) ns nh (2 EXP 28) s /\
           ht_storage (ht_term_hash cap) ts base s /\ ht_heads (ht_term_hash cap) ts heads (2 EXP 28) s /\
           ht_arena mb tms s)
      (\s. read RIP s = ra /\ read RSP s = word_add stack (word 8) /\
           (read RAX s = word 0 \/
            ?tm names'. ht_read_qualified prefix us vs (MAP val bs) = SOME tm /\
                 ht_name_commit names names' ctx nb nc nh s /\
                 ht_term_commit names' types nodes vs tm ctx base cap heads mb slots s))
      (MAYCHANGE [RIP;RSP;RAX;RDI;RSI;RDX;RCX;R8;R9;R10;R11] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_sub stack (word 144),144);
                  memory :> bytes(nb,16*nc);memory :> bytes(nh,8*(2 EXP 28));
                  memory :> bytes(base,16*cap);memory :> bytes(heads,8*(2 EXP 28));
                  memory :> bytes(mb,8*slots)] ,,
       MAYCHANGE [memory :> bytes64 (word_add ctx (word 8));
                  memory :> bytes64 (word_add ctx (word 72));
                  memory :> bytes64 (word_add ctx (word 128))])`;;

let HT_WRAPQ = ht_run_wrapd ht_wrapq_spec ht_wrapq_mc HT_WRAPQ_EXEC
  ht_qvar_mc HT_QVAR [`prefix:byte`]
  `ht_qvar_post prefix names types nodes us vs ns ts bs nb nc nh mb slots cap base heads s27`
  ht_qvar_post [ht_read_qualified;ht_var;ht_bind];;
