(* The logical archive may contain arbitrary data in retired slots.
   Distances continue to count every slot, including discarded proofs. *)
needs "../proof/implicit.ml";;

let ht_survives = new_definition
 `ht_survives live db old <=>
     LENGTH db = LENGTH old /\
     (!i. live i ==> ht_lookup db i = ht_lookup old i)`;;

let ht_live_cons = new_definition
 `ht_live_cons live i <=> i = 0 \/ live (i-1)`;;

let HT_SURVIVES_CONS = prove
 (`!live db old hp. ht_survives live db old
     ==> ht_survives (ht_live_cons live) (CONS hp db) (CONS hp old)`,
  REWRITE_TAC[ht_survives;ht_live_cons;ht_lookup;LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[EL;HD;TL;LT_SUC;NOT_SUC;SUC_SUB1] THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `i:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[]);;

let ht_live_rule = new_recursive_definition ht_rule_RECURSION
 `(ht_live_rule live (HRefl t) <=> T) /\
  (ht_live_rule live (HAssume t) <=> T) /\
  (ht_live_rule live (HBeta t) <=> T) /\
  (ht_live_rule live (HTrans i j) <=> live i /\ live j) /\
  (ht_live_rule live (HComb i j) <=> live i /\ live j) /\
  (ht_live_rule live (HAbs t i) <=> live i) /\
  (ht_live_rule live (HEqmp i j) <=> live i /\ live j) /\
  (ht_live_rule live (HDeduct i j) <=> live i /\ live j) /\
  (ht_live_rule live (HInst i sub) <=> live i) /\
  (ht_live_rule live (HType i tys) <=> live i)`;;

let HT_LIVE_EVAL = prove
 (`!live db old r. ht_survives live db old /\ ht_live_rule live r
     ==> ht_eval r db = ht_eval r old`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `r:ht_rule` (cases "ht_rule")) THEN
  REWRITE_TAC[ht_survives;ht_live_rule;ht_eval;ht_eqoperand] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let ht_live_request = new_recursive_definition ht_request_RECURSION
 `(ht_live_request live HIdle <=> T) /\
  (ht_live_request live (HOrdinary r) <=> ht_live_rule live r) /\
  (ht_live_request live (HIntroduce d p) <=> T) /\
  (ht_live_request live (HPostulate p) <=> T)`;;

let HT_LIVE_CLAIM = prove
 (`!live db old req policy ds. ht_survives live db old /\ ht_live_request live req ==>
     ht_full_claim policy ds db req = ht_full_claim policy ds old req`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `req:ht_request` (cases "ht_request")) THEN
  REWRITE_TAC[ht_live_request;FUN_EQ_THM;ht_full_claim;ht_set_step] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM (fun th -> REWRITE_TAC[MATCH_MP HT_LIVE_EVAL
   (CONJ (ASSUME `ht_survives live db old`) th)] THEN NO_TAC));;

let HT_LIVE_EMIT = prove
 (`!live db old ds r. ht_survives live db old /\ ht_live_rule live r ==>
     ht_implicit_emit ds db r = ht_implicit_emit ds old r`,
  REWRITE_TAC[ht_implicit_emit] THEN MESON_TAC[HT_LIVE_EVAL]);;

let HT_LIVE_SUBSET = prove
 (`!live db old ds i d. ht_survives live db old /\ live i ==>
     (ht_subset_test ds db i d <=> ht_subset_test ds old i d)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (SPEC `d:ht_entry` (cases "ht_entry")) THEN
  REWRITE_TAC[ht_survives;ht_subset_test] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let ht_sync = new_definition
 `ht_sync live (ds:ht_entry list,tys:type list,tms:term list,db,names:(num list)list,req:ht_request)
               (es,uts,ums,old,ns,r) <=>
     ds = es /\ tys = uts /\ tms = ums /\ ht_survives live db old /\ names = ns /\ req = r`;;

let ht_safe_line = new_definition
 `ht_safe_line live line (ds,tys,tms,db:(term list#term)list,names:(num list)list,req) <=>
    (ht_kind line = 3 ==> ht_live_request live req) /\
    (HD line = 65 ==> !d i. ht_full_subset ds tys tms (LENGTH db) (TL line) = SOME(d,i)
                            ==> live i) /\
    (HD line = 73 ==> !r. ht_read_inference tys tms (LENGTH db) (TL line) = SOME r
                            ==> ht_live_rule live r)`;;

let ht_after_line = new_definition
 `ht_after_line line live =
    if HD line = 73 \/ ht_kind line = 3 then ht_live_cons live else live`;;

let ht_transfer = new_definition
 `ht_transfer live x y <=>
     !s. x = SOME s ==> ?t. y = SOME t /\ ht_sync live s t`;;

let HT_TRANSFER_CASES = prove
 (`(!live y. ht_transfer live NONE y) /\
   (!live s t. ht_transfer live (SOME s) (SOME t) <=> ht_sync live s t) /\
   (!live b x y. ht_transfer live (if b then x else NONE) (if b then y else NONE)
                   <=> (b ==> ht_transfer live x y))`,
  REWRITE_TAC[ht_transfer;option_DISTINCT;option_INJ] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT;option_INJ] THEN MESON_TAC[]);;

let HT_TRANSFER_BIND = prove
 (`!live x f g. (!a. x = SOME a ==> ht_transfer live (f a) (g a))
                ==> ht_transfer live (ht_bind x f) (ht_bind x g)`,
  REWRITE_TAC[ht_transfer;HT_BIND] THEN MESON_TAC[]);;

let HT_SURVIVES_LENGTH = prove
 (`!live db old. ht_survives live db old ==> LENGTH db = LENGTH old`,
  SIMP_TAC[ht_survives]);;

let HT_TRANSFER_PUSH = prove
 (`!live line st orig.
     ht_sync live st orig /\ ht_safe_line live line st /\ HD line = 73
     ==> ht_transfer (ht_live_cons live)
           (ht_implicit_push (TL line) st) (ht_implicit_push (TL line) orig)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_sync;ht_safe_line] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_SURVIVES_LENGTH) THEN
  ASM_REWRITE_TAC[ht_implicit_push;HT_TRANSFER_CASES] THEN DISCH_TAC THEN
  MATCH_MP_TAC HT_TRANSFER_BIND THEN X_GEN_TAC `a:ht_rule` THEN DISCH_TAC THEN
  BETA_TAC THEN
  SUBGOAL_THEN `ht_live_rule live (a:ht_rule)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM (fun th ->
    REWRITE_TAC[MATCH_MP HT_LIVE_EMIT (CONJ th (ASSUME `ht_live_rule live (a:ht_rule)`))]) THEN
  MATCH_MP_TAC HT_TRANSFER_BIND THEN
  ASM_SIMP_TAC[HT_TRANSFER_CASES;ht_sync;HT_SURVIVES_CONS]);;

let HT_TRANSFER_FULL = prove
 (`!policy live line st orig.
     ht_sync live st orig /\ ht_safe_line live line st /\ ~(HD line = 73)
     ==> ht_transfer (ht_after_line line live)
           (ht_full_record policy line st) (ht_full_record policy line orig)`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_sync;ht_safe_line] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_SURVIVES_LENGTH) THEN
  ASM_REWRITE_TAC[ht_after_line;ht_full_record] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[HT_TRANSFER_CASES;ARITH_EQ]) THEN
  TRY (MATCH_MP_TAC HT_TRANSFER_BIND THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC) THEN
  ASM_SIMP_TAC[ht_full_install;HT_TRANSFER_CASES;ht_sync;HT_SURVIVES_CONS] THENL
   [FIRST_ASSUM (fun th ->
    let _ = MATCH_MP HT_SURVIVES_LENGTH th in
    FIRST_ASSUM (fun rule ->
      FIRST_ASSUM (fun eq ->
        let r = MATCH_MP rule eq in
        REWRITE_TAC[MATCH_MP HT_LIVE_CLAIM (CONJ th r)]))) THEN
  ASM_SIMP_TAC[HT_TRANSFER_CASES;ht_sync;HT_SURVIVES_CONS];
    SUBGOAL_THEN `(live:num->bool) (SND(a:ht_entry#num))` ASSUME_TAC THENL
   [ASM_MESON_TAC[PAIR]; ALL_TAC] THEN
  FIRST_ASSUM (fun th ->
    REWRITE_TAC[MATCH_MP HT_LIVE_SUBSET
      (CONJ th (ASSUME `(live:num->bool) (SND(a:ht_entry#num))`))]) THEN
  ASM_SIMP_TAC[HT_TRANSFER_CASES;ht_sync]]);;

let HT_TRANSFER_RECORD = prove
 (`!policy live line st orig st'.
     ht_sync live st orig /\ ht_safe_line live line st /\
     ht_implicit_record policy line st = SOME st'
     ==> ?orig'. ht_implicit_record policy line orig = SOME orig' /\
                ht_sync (ht_after_line line live) st' orig'`,
  SUBGOAL_THEN `!policy st. ht_full_record policy [] st = NONE` ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_full_record];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `line:num list = []` THENL
   [ASM_REWRITE_TAC[ht_implicit_record;option_DISTINCT]; ALL_TAC] THEN
  ASM_CASES_TAC `HD(line:num list) = 73` THEN ASM_REWRITE_TAC[ht_implicit_record] THENL
   [ASM_REWRITE_TAC[ht_after_line] THEN
    ASM_MESON_TAC[REWRITE_RULE[ht_transfer] HT_TRANSFER_PUSH];
    ASM_MESON_TAC[REWRITE_RULE[ht_transfer] HT_TRANSFER_FULL]]);;

let HT_TRANSFER_FINISH = prove
 (`!live st orig. live 0 /\ ht_sync live st orig
     ==> ht_full_finish st = ht_full_finish orig`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_sync;ht_full_finish;ht_survives] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let ht_scrub = new_recursive_definition list_RECURSION
 `(ht_scrub keep junk [] = []) /\
  (ht_scrub keep junk (CONS hp rest) =
    CONS (if keep 0 then hp else junk 0)
         (ht_scrub (\i. keep (SUC i)) (\i. junk (SUC i)) rest))`;;

let HT_SCRUB_LENGTH = prove
 (`!db keep junk. LENGTH (ht_scrub keep junk db) = LENGTH db`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ht_scrub;LENGTH]);;

let HT_SCRUB_LOOKUP = prove
 (`!db keep junk i. keep i
     ==> ht_lookup (ht_scrub keep junk db) i = ht_lookup db i`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[ht_scrub]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[ht_scrub;ht_lookup;HT_SCRUB_LENGTH;LENGTH;EL;TL;HD;LT_SUC] THENL
   [DISCH_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`\i. (keep:num->bool) (SUC i)`;
     `\i. (junk:num->term list#term) (SUC i)`;`i:num`] o check (is_forall o concl)) THEN
  REWRITE_TAC[ht_lookup;HT_SCRUB_LENGTH]);;

let ht_retire = new_definition
 `ht_retire keep junk
    (ds:ht_entry list,tys:type list,tms:term list,db:(term list#term)list,
     names:(num list)list,req:ht_request) =
    (ds,tys,tms,ht_scrub keep junk db,names,req)`;;

let HT_SYNC_RETIRE = prove
 (`!live st orig keep junk. ht_sync live st orig ==>
     ht_sync (\i. live i /\ keep i) (ht_retire keep junk st) orig`,
  REWRITE_TAC[FORALL_PAIR_THM;ht_sync;ht_retire;ht_survives;HT_SCRUB_LENGTH] THEN
  MESON_TAC[HT_SCRUB_LOOKUP]);;

(* keep n i is a hint after processing a line with n lines left.
   junk n i is unrestricted, including values from a reused allocation.
   Neither can restore an index that has already been retired. *)
let ht_sparse_fold = new_recursive_definition list_RECURSION
 `(ht_sparse_fold policy keep junk [] live st =
     if live 0 then ht_full_finish st else NONE) /\
  (ht_sparse_fold policy keep junk (CONS line lines) live st =
     if ht_safe_line live line st then
       ht_bind (ht_implicit_record policy line st) (\s.
         ht_sparse_fold policy keep junk lines
           (\i. ht_after_line line live i /\ keep (LENGTH lines) i)
           (ht_retire (keep (LENGTH lines)) (junk (LENGTH lines)) s))
     else NONE)`;;

let HT_SPARSE_FOLD = prove
 (`!policy keep junk lines live st orig result.
     ht_sync live st orig /\ ht_sparse_fold policy keep junk lines live st = SOME result
     ==> ht_implicit_fold policy lines orig = SOME result`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ht_sparse_fold;ht_implicit_fold;HT_OPTION_GUARD] THEN
    MESON_TAC[HT_TRANSFER_FINISH];
    REWRITE_TAC[ht_sparse_fold;ht_implicit_fold;HT_OPTION_GUARD;HT_BIND] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC (SPECL [`policy:term->bool`;`live:num->bool`;`h:num list`] HT_TRANSFER_RECORD) THEN
    DISCH_THEN (fun th ->
      FIRST_ASSUM (fun sync ->
        FIRST_ASSUM (fun safe ->
          FIRST_ASSUM (fun step ->
            MP_TAC (MATCH_MP th (CONJ sync (CONJ safe step))))))) THEN
    DISCH_THEN (X_CHOOSE_THEN
      `full:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `full:ht_entry list#type list#term list#(term list#term)list#(num list)list#ht_request` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM (MATCH_MP_TAC o check (is_forall o concl)) THEN
    FIRST_ASSUM (fun th ->
      let f,s = dest_comb(lhs(concl th)) in
      if not (is_const(fst(strip_comb f)) && fst(dest_const(fst(strip_comb f))) = "ht_sparse_fold")
      then failwith "expected sparse fold" else
      EXISTS_TAC (rand f) THEN EXISTS_TAC s THEN CONJ_TAC THENL
       [MATCH_MP_TAC HT_SYNC_RETIRE THEN ASM_REWRITE_TAC[ETA_AX]; ACCEPT_TAC th])]);;

let ht_sparse_check = new_definition
 `ht_sparse_check policy keep junk bs =
    ht_bind (ht_lines bs) (\ls.
      if ~(ls = []) /\ HD ls = ht_text "HOLTrace 1 implicit-1"
      then ht_sparse_fold policy keep junk (TL ls) (\i. F) ht_full_initial
      else NONE)`;;

let HT_SPARSE_REFINES = prove
 (`!policy keep junk bs result. ht_sparse_check policy keep junk bs = SOME result
     ==> ht_implicit_check policy bs = SOME result`,
  REWRITE_TAC[ht_sparse_check;ht_implicit_check;HT_OPTION_GUARD;HT_BIND] THEN
  SUBGOAL_THEN `ht_sync (\i. F) ht_full_initial ht_full_initial` ASSUME_TAC THENL
   [REWRITE_TAC[ht_sync;ht_full_initial;ht_survives];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `x:(num list)list` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM (fun fold ->
    FIRST_ASSUM (fun sync -> MATCH_ACCEPT_TAC (MATCH_MP HT_SPARSE_FOLD (CONJ sync fold)))));;

let HT_SPARSE_SOUND = prove
 (`!policy keep junk bs ds h p.
    ht_sparse_check policy keep junk bs = SOME(ds,h,p)
    ==> ht_theory policy ds /\ ht_xproof policy ds h p`,
  MESON_TAC[HT_SPARSE_REFINES;HT_IMPLICIT_CHECK_SOUND]);;

let ht_sparse_fermat = new_definition
 `ht_sparse_fermat keep junk bs =
    ht_bind (ht_sparse_check ht_flt_policy keep junk bs)
      (\r. if SND r = ([],ht_flt_goal) /\ ALL (\d. MEM d (FST r)) ht_flt_plan
           then SOME(FST r) else NONE)`;;

let HT_SPARSE_FERMAT_REFINES = prove
 (`!keep junk bs ds. ht_sparse_fermat keep junk bs = SOME ds
    ==> ht_implicit_fermat bs = SOME ds`,
  REWRITE_TAC[ht_sparse_fermat;ht_implicit_fermat;HT_BIND] THEN
  MESON_TAC[HT_SPARSE_REFINES]);;

let HT_SPARSE_FERMAT = prove
 (`!keep junk bs ds. ht_sparse_fermat keep junk bs = SOME ds
    ==> ht_pflt_result (MAP ht_translate ds)`,
  MESON_TAC[HT_SPARSE_FERMAT_REFINES;HT_IMPLICIT_FERMAT]);;

let HT_SPARSE_ARITH = prove
 (`!keep junk bs ds. ht_sparse_fermat keep junk bs = SOME ds ==>
    !(u:ht_cosmos) i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i ==>
    (!n x y z:num.
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n))`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun th ->
    ACCEPT_TAC (MATCH_MP HT_PFLT_ARITH (MATCH_MP HT_SPARSE_FERMAT th))));;
