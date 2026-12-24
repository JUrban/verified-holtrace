(* The physical theorem store has an arbitrary placement function. A
   slot holds an absolute owner number as well as a sequent. Checking
   ownership on every use allows even adversarially chosen collisions. *)
needs "../proof/retire.ml";;

let ht_bank = new_recursive_definition num_RECURSION
 `(ht_bank place (slots:num->num#term list#term) 0 = []) /\
  (ht_bank place slots (SUC n) =
    CONS (SND(slots(place n))) (ht_bank place slots n))`;;

let ht_owner = new_definition
 `ht_owner place (slots:num->num#term list#term) n i <=>
    i < n /\ FST(slots(place(n - SUC i))) = n - SUC i`;;

let ht_reuse = new_definition
 `ht_reuse place (slots:num->num#term list#term) n hp p =
    if p = place n then (n,hp) else slots p`;;

let HT_BANK_LENGTH = prove
 (`!place slots n. LENGTH(ht_bank place slots n) = n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ht_bank;LENGTH]);;

let HT_BANK_EL = prove
 (`!place slots n i. i < n
     ==> EL i (ht_bank place slots n) = SND(slots(place(n - SUC i)))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ht_bank;EL;HD;TL;SUB_SUC;SUB_0;LT_SUC]);;

let HT_OWNER_NEXT = prove
 (`!place slots n hp i.
    ht_owner place (ht_reuse place slots n hp) (SUC n) i
    ==> ht_live_cons (ht_owner place slots n) i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_live_cons;ht_owner;ht_reuse] THEN
  SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[NOT_SUC;LT_SUC;SUC_SUB1;SUB_SUC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST] THEN ARITH_TAC);;

let HT_BANK_PUSH = prove
 (`!place slots n hp.
    ht_survives (ht_owner place (ht_reuse place slots n hp) (SUC n))
      (ht_bank place (ht_reuse place slots n hp) (SUC n))
      (CONS hp (ht_bank place slots n))`,
  REWRITE_TAC[ht_survives;HT_BANK_LENGTH;LENGTH;ht_owner;ht_lookup] THEN
  REPEAT GEN_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[ht_bank;EL;HD;TL;ht_reuse;SUB_SUC;SUB_0;LT_SUC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[HT_BANK_EL;ht_reuse] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST] THEN ASM_ARITH_TAC);;

let ht_bank_add = new_definition
 `ht_bank_add line <=> HD line = 73 \/ ht_kind line = 3`;;

let ht_bank_db = new_definition
 `ht_bank_db (ds:ht_entry list,tys:type list,tms:term list,db:(term list#term)list,
              names:(num list)list,req:ht_request) = db`;;

let HT_BANK_RECORD = prove
 (`!policy line st s.
    ht_implicit_record policy line st = SOME s ==>
    ht_bank_db s =
      (if ht_bank_add line then CONS (HD(ht_bank_db s)) (ht_bank_db st)
       else ht_bank_db st)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_implicit_record;ht_bank_add;ht_bank_db] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `line:num list = []` THENL
   [ASM_REWRITE_TAC[ht_full_record;option_DISTINCT];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[ht_implicit_push;HT_OPTION_GUARD;HT_BIND;option_INJ;PAIR_EQ] THEN
    STRIP_TAC THEN ASM_MESON_TAC[HD];
    ASM_REWRITE_TAC[ht_full_record] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ]) THEN
    REWRITE_TAC[HT_BIND;ht_full_install;HT_OPTION_GUARD;option_INJ;option_DISTINCT;PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
    ASM_REWRITE_TAC[HD]]);;

let ht_bank_decode = new_definition
 `ht_bank_decode place (ds,tys,tms,n,slots,names,req) =
    (ds,tys,tms,ht_bank place slots n,names,req)`;;

let ht_bank_live = new_definition
 `ht_bank_live place (ds,tys,tms,n,slots,names,req) = ht_owner place slots n`;;

let ht_bank_room = new_definition
 `ht_bank_room cap (place:num->num) (ds,tys,tms,n,slots,names,req) <=>
    place n < cap`;;

let ht_bank_pack = new_definition
 `ht_bank_pack place add (ds,tys,tms,n,slots,names,req)
     (es,uts,ums,db,ns,r) =
    if add then (es,uts,ums,SUC n,ht_reuse place slots n (HD db),ns,r)
    else (es,uts,ums,n,slots,ns,r)`;;

let HT_BANK_SYNC = prove
 (`!place line st s full.
    ht_sync (ht_after_line line (ht_bank_live place st)) s full /\
    ht_bank_db s =
      (if ht_bank_add line then CONS (HD(ht_bank_db s)) (ht_bank_db (ht_bank_decode place st))
       else ht_bank_db (ht_bank_decode place st))
    ==> ht_sync (ht_bank_live place (ht_bank_pack place (ht_bank_add line) st s))
                (ht_bank_decode place (ht_bank_pack place (ht_bank_add line) st s)) full`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_sync;ht_after_line;ht_bank_add;ht_bank_db;
              ht_bank_live;ht_bank_pack;ht_bank_decode] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[ht_bank_decode;ht_bank_live;ht_sync] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM (fun th ->
      let l,r = dest_eq(concl th) in
      let hp,b = dest_binary "CONS" r in
      let g,params = strip_comb b in
      MP_TAC (SPECL (params @ [hp]) HT_BANK_PUSH));
    ASM_MESON_TAC[]] THEN
  RULE_ASSUM_TAC (REWRITE_RULE[ht_survives]) THEN
  REWRITE_TAC[ht_survives] THEN ASM_MESON_TAC[HT_OWNER_NEXT]);;

let ht_bank_fold = new_recursive_definition list_RECURSION
 `(ht_bank_fold policy cap place [] st =
    if ht_bank_live place st 0 then ht_full_finish (ht_bank_decode place st) else NONE) /\
  (ht_bank_fold policy cap place (CONS line lines) st =
    if (ht_bank_add line ==> ht_bank_room cap place st) /\
       ht_safe_line (ht_bank_live place st) line (ht_bank_decode place st)
    then ht_bind (ht_implicit_record policy line (ht_bank_decode place st)) (\s.
           ht_bank_fold policy cap place lines (ht_bank_pack place (ht_bank_add line) st s))
    else NONE)`;;

let HT_BANK_FOLD = prove
 (`!policy cap place lines st orig result.
    ht_sync (ht_bank_live place st) (ht_bank_decode place st) orig /\
    ht_bank_fold policy cap place lines st = SOME result
    ==> ht_implicit_fold policy lines orig = SOME result`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_bank_fold;ht_implicit_fold;HT_OPTION_GUARD] THEN
    MESON_TAC[HT_TRANSFER_FINISH];
    REWRITE_TAC[ht_bank_fold;ht_implicit_fold;HT_OPTION_GUARD;HT_BIND] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM (fun sync ->
      FIRST_ASSUM (fun safe ->
        FIRST_ASSUM (fun step ->
          MP_TAC (MATCH_MP HT_TRANSFER_RECORD (CONJ sync (CONJ safe step)))))) THEN
    DISCH_THEN (X_CHOOSE_THEN
      `full:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `full:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM (MATCH_MP_TAC o check (is_forall o concl)) THEN
    FIRST_ASSUM (fun th ->
      let f,s = dest_comb(lhs(concl th)) in
      if fst(dest_const(fst(strip_comb f))) <> "ht_bank_fold" then failwith "expected bank fold" else
      EXISTS_TAC s THEN CONJ_TAC THENL
       [MATCH_MP_TAC HT_BANK_SYNC THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM (MATCH_ACCEPT_TAC o MATCH_MP HT_BANK_RECORD);
        ACCEPT_TAC th])]);;

let ht_bank_check = new_definition
 `ht_bank_check policy cap place slots bs =
    ht_bind (ht_lines bs) (\ls.
      if ~(ls = []) /\ HD ls = ht_text "HOLTrace 1 implicit-1"
      then ht_bank_fold policy cap place (TL ls) ([],[],[],0,slots,[],HIdle)
      else NONE)`;;

let HT_BANK_REFINES = prove
 (`!policy cap place slots bs result. ht_bank_check policy cap place slots bs = SOME result
     ==> ht_implicit_check policy bs = SOME result`,
  REWRITE_TAC[ht_bank_check;ht_implicit_check;HT_OPTION_GUARD;HT_BIND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `x:(num list)list` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (fun fold ->
    let f,s = dest_comb(lhs(concl fold)) in
    if fst(dest_const(fst(strip_comb f))) <> "ht_bank_fold" then failwith "expected bank fold" else
    MATCH_MP_TAC (SPECL [`policy:term->bool`;`cap:num`;`place:num->num`;
                         `TL(x:(num list)list)`;s] HT_BANK_FOLD) THEN
    ASM_REWRITE_TAC[ht_bank_live;ht_bank_decode;ht_full_initial;ht_sync;ht_survives;ht_bank]));;

let HT_BANK_SOUND = prove
 (`!policy cap place slots bs ds h p.
    ht_bank_check policy cap place slots bs = SOME(ds,h,p)
    ==> ht_theory policy ds /\ ht_xproof policy ds h p`,
  MESON_TAC[HT_BANK_REFINES;HT_IMPLICIT_CHECK_SOUND]);;

let ht_bank_fermat = new_definition
 `ht_bank_fermat cap place slots bs =
    ht_bind (ht_bank_check ht_flt_policy cap place slots bs)
      (\r. if SND r = ([],ht_flt_goal) /\ ALL (\d. MEM d (FST r)) ht_flt_plan
           then SOME(FST r) else NONE)`;;

let HT_BANK_FERMAT_REFINES = prove
 (`!cap place slots bs ds. ht_bank_fermat cap place slots bs = SOME ds
    ==> ht_implicit_fermat bs = SOME ds`,
  REWRITE_TAC[ht_bank_fermat;ht_implicit_fermat;HT_BIND] THEN
  MESON_TAC[HT_BANK_REFINES]);;

let HT_BANK_FERMAT = prove
 (`!cap place slots bs ds. ht_bank_fermat cap place slots bs = SOME ds
    ==> ht_pflt_result (MAP ht_translate ds)`,
  MESON_TAC[HT_BANK_FERMAT_REFINES;HT_IMPLICIT_FERMAT]);;

let HT_BANK_ARITH = prove
 (`!cap place slots bs ds. ht_bank_fermat cap place slots bs = SOME ds ==>
    !(u:ht_cosmos) i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i ==>
    (!n x y z:num.
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n))`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    ACCEPT_TAC (MATCH_MP HT_PFLT_ARITH (MATCH_MP HT_BANK_FERMAT th))));;
