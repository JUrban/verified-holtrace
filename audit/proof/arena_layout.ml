(* The caller supplies one sparse mapping and the external, read-only
   inputs. The stack includes its return word. The internal placement is
   computed by reserve.S, so it is absent from this predicate. *)
needs "../../proof/reserve_bounds.ml";;

let ht_arena_external = new_definition
 `ht_arena_external pc stack a bs ctx ptr ws root pins axs vr vectors <=>
    let space = [(ctx:int64,60*2 EXP 30); (word_sub stack (word 3146264):int64,3146272)] in
    LENGTH(bs:byte list) < 2 EXP 64 - 1 /\ LENGTH(ws:int16 list) < 2 EXP 64 /\
    LENGTH pins < 2 EXP 64 /\ ALL ht_pin_bounds pins /\ ALL ht_td_empty_row pins /\
    ALL (\v. LENGTH(SND v) < 2 EXP 64) vectors /\
    PAIRWISE nonoverlapping space /\
    ALLPAIRS nonoverlapping
      [(word_sub (word pc) (word 515),26621); (a,LENGTH bs); (ptr,2*LENGTH ws)] space /\
    (!k. k < 3 ==> LENGTH(SND(axs k):int16 list) < 2 EXP 64 /\
                   ALL (nonoverlapping (FST(axs k),2*LENGTH(SND(axs k)))) space) /\
    ht_pins_clear root pins space /\ ht_td_vector_clear vr vectors space`;;

let HT_MAP_PINS = prove
 (`!base pins small big. ht_pins_clear base pins big /\ ht_subwrites small big
     ==> ht_pins_clear base pins small`,
  REWRITE_TAC[ht_pins_clear;ht_subwrites;GSYM ALLPAIRS_MEM;GSYM ALL_MEM] THEN MESON_TAC[]);;

let HT_MAP_VECTORS = prove
 (`!vs pin small big. ht_td_vector_clear pin vs big /\ ht_subwrites small big
     ==> ht_td_vector_clear pin vs small`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ht_td_vector_clear;ht_sg_clear] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM (fun h -> CONJ_TAC THEN MATCH_MP_TAC (REWRITE_RULE[ht_subwrites] h)) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `big:(int64#num)list` THEN ASM_REWRITE_TAC[]]);;

let HT_MAP_SUB = prove
 (`!r x y:int64#num. nonoverlapping r x /\ contained y x ==> nonoverlapping r y`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`p1:int64`;`p2:num`;`p1':int64`;`p2':num`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[contained;CONTAINED_MODULO_REFL;LE_REFL]);;

let HT_MAP_CONS = prove
 (`!p n xs a b. (contained (p:int64,n) a \/ contained (p,n) b) /\ ht_subwrites xs [a;b]
       ==> ht_subwrites (CONS (p,n) xs) [a;b]`,
  REWRITE_TAC[ht_subwrites;ALL] THEN MESON_TAC[HT_MAP_SUB]);;

let HT_MAP_NONE = prove
 (`!xs. ht_subwrites ([]:(int64#num)list) xs`,
  REWRITE_TAC[ht_subwrites;ALL]);;

let HT_MAP_THREE = prove
 (`!P. (!k. k < 3 ==> P k) <=> P 0 /\ P 1 /\ P 2`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun h -> REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV (SPEC `0` h);
       CONV_RULE NUM_REDUCE_CONV (SPEC `1` h);CONV_RULE NUM_REDUCE_CONV (SPEC `2` h)]);
    REPEAT STRIP_TAC THEN SUBGOAL_THEN `k=0 \/ k=1 \/ k=2` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_REWRITE_TAC[];ASM_REWRITE_TAC[];ASM_REWRITE_TAC[]]]);;

let HT_MAP_TAIL = prove
 (`LENGTH ht_ten_tail = 6565`,
  MP_TAC HT_TEN_LENGTH THEN REWRITE_TAC[ht_nine_program;LENGTH_APPEND;
    fst HT_DRIVE_EXEC;fst HT_DISPATCH_EXEC;fst HT_FIXED_EXEC;fst HT_SUB_EXEC;
    fst HT_CLAIMS_EXEC;fst HT_TARGET_EXEC;HT_READY_LENGTH] THEN ARITH_TAC);;

let HT_MAP_CORE = prove
 (`!ctx cap. cap < 2 EXP 29 ==> ht_space (ht_reserve_layout ctx cap)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP (SPECL [`ctx:int64`;`cap:num`] HT_ARENA_BOUNDS) (ASSUME `cap < 2 EXP 29`)) THEN
  REWRITE_TAC[ht_arena_blocks;PAIRWISE_APPEND;ht_reserve_layout;ht_space] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HT_MAP_OFFSET = prove
 (`!p q:int64. !i n m. word_add q (word i) = p /\ i+n <= m
      ==> contained (p,n) (q,m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  REWRITE_TAC[CONTAINED_QFREE;WORD_RULE `word_sub (word_add c x) c:int64 = x`] THEN
  MP_TAC(MATCH_MP (SPECL [`i:num`;`i:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))
    (SPEC `i:num` LE_REFL)) THEN ASM_ARITH_TAC);;

let HT_MAP_BACK = prove
 (`!p endp:int64. !k n m d. word_add p (word k) = endp /\ k <= m /\ n <= k+d
   ==> contained (p,n) (word_sub endp (word m),m+d)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC HT_MAP_OFFSET THEN EXISTS_TAC `m-k:num` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE;ASM_ARITH_TAC]);;

let HT_MAP_LIFT = prove
 (`!a b x y:int64#num. nonoverlapping a b /\ contained x a /\ contained y b
    ==> nonoverlapping x y`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SUBREGIONS]);;

let HT_MAP_MERGE = prove
 (`!x y z:int64#num. contained x y /\ contained y z ==> contained x z`,
  REWRITE_TAC[FORALL_PAIR_THM;contained] THEN MESON_TAC[CONTAINED_MODULO_TRANS]);;

(* Expand the existing component contracts, using the proved lengths
   of the instruction lists. Keep space and vector predicates abstract. *)
let ht_map_definitions = [
  ht_ai_room;ht_aj_gate;ht_aj_room;ht_aj_site;ht_aj_work;
  ht_aj_writes;ht_al_check;ht_al_clear;ht_al_guard;ht_al_put;
  ht_al_room;ht_al_site;ht_al_tail_room;ht_al_types;ht_al_writes;
  ht_an_scratch;ht_ar_top;ht_asc_site;ht_at_inner;ht_at_site;
  ht_at_stack;ht_at_top;ht_at_writes;ht_aw_clear;ht_aw_site;
  ht_aw_writes;ht_b_layout;ht_b_writes;ht_boot;ht_bp_clear;
  ht_bp_site;ht_bp_ws;ht_chn_site;ht_chn_writes;ht_ck_clear;
  ht_ck_writes;ht_claim_buffers;ht_cursor;ht_drive_storage;ht_ev_clear;
  ht_ev_layout;ht_ev_other;ht_ev_place;ht_ev_slash_place;ht_fact_layout;
  ht_i_areas;ht_i_clear;ht_i_code_clear;ht_i_hold_clear;ht_i_place;
  ht_ic_areas;ht_ic_pass;ht_ic_place;ht_ic_safe;ht_ic_shared;
  ht_iv_space;ht_iv_writes;ht_known_clear;ht_label_space;ht_link_clear;
  ht_link_place;ht_mclose_place;ht_name_regions;ht_nm_writes;ht_ob_layout;
  ht_oc_area;ht_on_wire;ht_operators;ht_oq_space;ht_outer_archive_place;
  ht_outer_base_clear;ht_outer_changes;ht_outer_compare_place;ht_outer_isolated;ht_outer_live_place;
  ht_outer_lookup_space;ht_outer_names;ht_outer_qplace;ht_outer_slot_clear;ht_pc_areas;
  ht_pc_place;ht_pc_writes;ht_place;ht_precache_place;ht_project_layout;
  ht_project_place;ht_project_site;ht_projection_regions;ht_proof_clear;ht_proof_regions;
  ht_queue_boot;ht_queue_place;ht_qwrites;ht_ready_place;ht_regions;
  ht_reserve_layout;ht_reserve_pool;ht_reserve_region;ht_reserve_space;ht_room_for;
  ht_sc_area;ht_scale_a_space;ht_scale_config;ht_scale_layout;ht_scale_spaces;
  ht_scratch;ht_sg_clear;ht_sg_layout;ht_sg_place;ht_slash_area;
  ht_slash_writes;ht_sq_place;ht_sq_writes;ht_start_buffers;ht_start_ctx;
  ht_start_external;ht_start_guard;ht_start_mapping;ht_start_site;ht_start_static;
  ht_start_views;ht_start_writes;ht_suite_layout;ht_t_place;ht_t_safe;
  ht_t_writes;ht_tc_room;ht_tc_scratch;ht_td_a_writes;ht_td_arrays;
  ht_td_b_space;ht_td_b_writes;ht_td_book_clear;ht_td_c_clear;ht_td_c_space;
  ht_td_c_writes;ht_td_const_space;ht_td_croute;ht_td_cspace;ht_td_d_space;
  ht_td_d_writes;ht_td_decl_space;ht_td_def_space;ht_td_exit_clear;ht_td_extra_clear;
  ht_td_fixed_clear;ht_td_growth_clear;ht_td_law_space;ht_td_law_writes;ht_td_monitor;
  ht_td_monitor_space;ht_td_monitor_writes;ht_td_ordinary_space;ht_td_pick_space;ht_td_publish_clear;
  ht_td_reader_space;ht_td_saved_clear;ht_td_slot_space;ht_td_sp;ht_td_space;
  ht_td_span;ht_td_user_space;ht_td_x_space;ht_td_x_writes;ht_ten_space;
  ht_term_regions;ht_tg_a_clear;ht_tg_a_site;ht_tg_a_writes;ht_tg_arr;
  ht_tg_b_room;ht_tg_buf;ht_tg_d_room;ht_tg_open_writes;ht_tg_restore_site;
  ht_tg_sp;ht_tg_start_room;ht_tg_t_clear;ht_tg_t_site;ht_tg_tag;
  ht_ts_site;ht_tv_space;ht_ty_site;ht_ty_writes;ht_tyops;
  ht_type_regions;ht_visit_area;ht_writable;ht_xa_place;ht_xa_safe];;
let ht_map_lengths = [HT_READY_LENGTH;HT_SRULE_LENGTH;HT_TRULE_LENGTH;fst HT_CLAIMS_EXEC;
 fst HT_DISPATCH_EXEC;fst HT_DRIVE_EXEC;fst HT_EXPORTGATE_EXEC;fst HT_FIXED_EXEC;
 fst HT_MCLOSE_EXEC;fst HT_MPROJECT_EXEC;fst HT_PRECACHE_EXEC;fst HT_SLASH_EXEC;
 fst HT_SUB_EXEC;fst HT_TARGET_EXEC;fst HT_WRAPQ_EXEC];;

let ht_map_external = ASSUME (lhs(concl(SPEC_ALL ht_arena_external)));;
let ht_map_capacity = ASSUME `cap < 2 EXP 29`;;
let ht_map_external_facts () = REWRITE_RULE[ht_arena_external;LET_DEF;LET_END_DEF;PAIRWISE;ALLPAIRS;ALL;HT_MAP_THREE] ht_map_external;;
let ht_map_reductions = [HT_MAP_THREE;FORALL_BOOL_THM;HT_MAP_TAIL;ht_operators;ht_full_db;ALL;LENGTH];;
let ht_map_expand () =
  let base = lhs(concl(SPEC_ALL ht_reserve_space)) in
  let defs = ht_map_definitions @ ht_map_lengths @ [LET_DEF;LET_END_DEF;PAIR_EQ;FST;SND;APPEND;
    LENGTH;LENGTH_APPEND;ALL;ALLPAIRS;PAIRWISE;ht_ah_area] in
  (REWRITE_CONV defs THENC REWRITE_CONV ht_map_reductions) base;;
let ht_map_bounds () = REWRITE_RULE[ht_arena_blocks;ht_reserve_region;ht_reserve_layout;ht_reserve_pool;
   ht_regions;ht_proof_regions;ht_projection_regions;TL;APPEND;PAIRWISE;ALL]
   (MATCH_MP (SPECL [`ctx:int64`;`cap:num`] HT_ARENA_BOUNDS) ht_map_capacity);;
let ht_map_core () = REWRITE_RULE[ht_reserve_layout;ht_reserve_region]
  (MATCH_MP (SPEC_ALL HT_MAP_CORE) ht_map_capacity);;

(* Supply witnesses for the projection pool and the named regions of
   the archive. Rebuild the conjunction tree directly so that identical
   leaves of the expanded contracts can share a proof. *)
let ht_map_witnesses t =
  let vs,body=strip_exists t in
  if length vs=7 then
    let vals=map lhand (conjuncts(lhand body)) in
    vals,REWRITE_CONV[]
  else
    let named t = try fst(dest_const(fst(strip_comb t)))="ht_ah_separate" && type_of t=bool_ty with Failure _ -> false in
    let sub=find_term named body in
    let def=rhs(concl(REWRITE_CONV[ht_ah_separate;ht_ah_area;ht_regions;ht_proof_regions;APPEND;FST] sub)) in
    let guard=rhs(last(conjuncts def)) and places=dest_list(rhs(el 3 (conjuncts def))) in
    let live=map mk_small_numeral (1--length places) in
    let v=mk_var("ii",`:num`) in
    let region=mk_abs(v,itlist2 (fun n place r -> mk_cond(mk_eq(v,n),place,r)) live places guard) in
    [region;mk_list(`0`::live,`:num`);mk_list(live,`:num`);`0`],
    ONCE_DEPTH_CONV (fun t -> if not(named t) then failwith "named" else
     (REWRITE_CONV[ht_ah_separate;ht_ah_area;ht_regions;ht_proof_regions;FST;APPEND;
          ALL;MEM;MAP] THENC DEPTH_CONV NUM_EQ_CONV THENC REWRITE_CONV[PAIRWISE;ALL;CONS_11]) t);;

let ht_map_rebuild solve tm =
  let rec prove_term loc t =
    if is_conj t then CONJ (prove_term loc (lhand t)) (prove_term loc (rand t))
    else if is_forall t then let v,b = dest_forall t in GEN v (prove_term loc b)
    else if is_imp t then let a,b=dest_imp t in
      DISCH a (prove_term (CONJUNCTS (ASSUME a) @ loc) b)
    else if is_exists t then
      let vals,reduce = ht_map_witnesses t in
      let rec intro t vals = match vals with
        [] -> let th=reduce t in EQ_MP (SYM th) (prove_term loc (rhs(concl th)))
      | h::tl -> let v,b=dest_exists t in EXISTS(t,h) (intro (vsubst[h,v] b) tl)
      in intro t vals
    else solve loc t in
  prove_term [] tm;;

let HT_MAP_REFL = prove
 (`!x:int64#num. contained x x`,
  REWRITE_TAC[FORALL_PAIR_THM;contained;CONTAINED_MODULO_REFL;LE_REFL]);;

(* These offsets and block numbers only select proof attempts. Each
   inclusion and disjointness is proved in HOL, including the two
   directories whose addresses depend on the current entry count. *)
let ht_map_offset =
  let n tm = dest_small_numeral(rhs(concl(NUM_REDUCE_CONV tm))) in
  let rec locate tm =
    match strip_comb tm with
    | c,[p;q] when is_const c && fst(dest_const c) = "word_add" -> locate p + n(rand q)
    | c,[p;q] when is_const c && fst(dest_const c) = "word_sub" -> locate p - n(rand q)
    | c,[x] when is_const c && fst(dest_const c) = "word" -> n(vsubst[`0`,`pc:num`] x)
    | _ -> 0 in locate;;

let ht_map_contains x y =
  let p,n=dest_pair x and q,m=dest_pair y in
  if x=y then SPEC x HT_MAP_REFL else
  let off=mk_small_numeral(ht_map_offset p - ht_map_offset q) in
  let th=SPECL [p;q;off;n;m] HT_MAP_OFFSET in
  let a,b=dest_conj(lhand(concl th)) in
  let le=try EQT_ELIM(NUM_REDUCE_CONV b) with Failure _ ->
      TAC_PROOF(([],b),ASSUME_TAC ht_map_capacity THEN ASM_ARITH_TAC) in
  let eq = EQT_ELIM ((NUM_REDUCE_CONV THENC TRY_CONV (EQT_INTRO o WORD_RULE)) a) in
  MP th (CONJ eq le);;

let ht_map_solver extra =
  let facts=Hashtbl.create 401 in
  let make k a b = list_mk_comb(k,[a;b]) in
  let gap = make `nonoverlapping:(int64#num)->(int64#num)->bool` in
  let ctd = make `contained:(int64#num)->(int64#num)->bool` in
  let add th=Hashtbl.replace facts (concl th) th in
  let lookup t=try Hashtbl.find facts t with Not_found -> failwith "absent" in
  let both a b=try lookup(gap a b) with Failure _ ->
    EQ_MP (ISPECL [lhand b;lhand a;rand b;rand a] NONOVERLAPPING_SYM) (lookup(gap b a)) in
  let external_facts=ht_map_external_facts() and bounds=ht_map_bounds() in
  do_list add (CONJUNCTS extra @ CONJUNCTS external_facts @ CONJUNCTS bounds);
  add(ht_map_core());
  (* Use pairwise separation of parent blocks before doing arithmetic. *)
  let blocks = map (lhand o concl) (CONJUNCTS(CONJUNCT2 bounds)) in
  let space = `[(ctx:int64,60*2 EXP 30); (word_sub stack (word 3146264):int64,3146272)]` in
  let arena,work = match dest_list space with [u;v] -> u,v | _ -> failwith "space" in
  let code = `word_sub (word pc) (word 515):int64,26621` in
  let inside loc x y =
    let tm=ctd x y in
    try lookup tm with Failure _ ->
    let th=if vfree_in `i:num` x then
      TAC_PROOF(([],tm),MATCH_MP_TAC HT_MAP_OFFSET THEN EXISTS_TAC `i:num` THEN
         REWRITE_TAC[] THEN MAP_EVERY ASSUME_TAC loc THEN ASM_ARITH_TAC)
    else if vfree_in `p:int64` x || vfree_in `q:int64` x then
      (* p and q grow down from GiB 59 and 60, respectively. *)
      let first=vfree_in `p:int64` x in
      let atzero=is_var(fst(dest_pair x)) in
      let mstep=if first then `32` else `64` in
      let n=if atzero then `SUC n` else `n:num` in
      let k=mk_comb(mk_comb(`( * ):num->num->num`,mstep),n) in
      let p,l=dest_pair x and base,_=dest_pair y in
      let endp= lhand base in
      let m=rand(rand base) and d=if first then `32` else `0` in
      let h=SPECL [p;endp;k;l;m;d] HT_MAP_BACK in
      TAC_PROOF(([],tm),CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC(CONV_RULE NUM_REDUCE_CONV h) THEN
          MAP_EVERY (ASSUME_TAC o CONV_RULE NUM_REDUCE_CONV) loc THEN CONJ_TAC THENL
           [ASM_REWRITE_TAC[MULT_CLAUSES;WORD_ADD;WORD_ADD_ASSOC];ASM_ARITH_TAC])
    else ht_map_contains x y in add th; th in
  let group x =
    if vfree_in `ctx:int64` x || vfree_in `p:int64` x || vfree_in `q:int64` x then arena
    else if vfree_in `stack:int64` x then work
    else if vfree_in `pc:num` x then code else x in
  let header=`ctx:int64,512` in
  let block_uncached x =
    if vfree_in `p:int64` x then el 21 blocks
    else if vfree_in `q:int64` x then el 22 blocks
    else if vfree_in `i:num` x then header
    else let i=ht_map_offset(fst(dest_pair x)) in
      if i<512 then header else
      find (fun t -> let j=ht_map_offset(fst(dest_pair t)) in j>=512 && j<=i && i<j+1073741824) (rev blocks) in
  let regions=Hashtbl.create 251 in
  let block x=try Hashtbl.find regions x with Not_found ->
    let y=block_uncached x in Hashtbl.add regions x y; y in
  let outer loc x =
    let y=group x in
    if y<>arena || block x=arena then inside loc x y else
    let h=block x in MATCH_MP HT_MAP_MERGE (CONJ (inside loc x h) (inside loc h y)) in
  let rec writes loc xs =
    match dest_list xs with
    | [] -> ISPEC space HT_MAP_NONE
    | x::_ ->
        let h=outer loc x in
        let single = if group x=arena then DISJ1 h (ctd x work) else DISJ2 (ctd x arena) h in
        MATCH_MP HT_MAP_CONS (CONJ single (writes loc (rand xs))) in
  let local_rule loc x y =
    let a=group x and b=group y in
    if a<>b then MATCH_MP HT_MAP_LIFT (CONJ(both a b)(CONJ(outer loc x)(outer loc y)))
    else if a=arena && block x <> arena && block y <> arena && block x<>block y then
      let h=block x and k=block y in
      let larger=try both h k with Failure _ ->
        let th=TAC_PROOF(([],gap h k),ASSUME_TAC ht_map_capacity THEN NONOVERLAPPING_TAC) in add th; th in
      MATCH_MP HT_MAP_LIFT (CONJ larger(CONJ(inside loc x h)(inside loc y k)))
    else if vfree_in `i:num` x then
      TAC_PROOF(([],gap x y),MATCH_MP_TAC HT_ARENA_GAP THEN MAP_EVERY ASSUME_TAC loc THEN ASM_ARITH_TAC)
    else TAC_PROOF(([],gap x y),MAP_EVERY ASSUME_TAC (ht_map_capacity::loc) THEN NONOVERLAPPING_TAC) in
  let solve loc t =
    try lookup t with Failure _ ->
    let th=match strip_comb t with
      | c,[x;y] when c=`nonoverlapping:(int64#num)->(int64#num)->bool` -> local_rule loc x y
      | c,[p;q;xs] when c=fst(strip_comb(lhs(concl(SPEC_ALL ht_pins_clear)))) ->
        MATCH_MP HT_MAP_PINS (CONJ (lookup(mk_comb(rator t,space))) (writes loc xs))
      | c,[p;q;xs] when is_const c && fst(dest_const c)="ht_td_vector_clear" ->
        MATCH_MP HT_MAP_VECTORS (CONJ (lookup(mk_comb(rator t,space))) (writes loc xs))
      | _ -> TAC_PROOF(([],t),ASSUME_TAC ht_map_capacity THEN ASSUME_TAC(CONJUNCT1 external_facts) THEN ASM_ARITH_TAC) in
    if not(aconv t (concl th)) then failwith "wrong formula";
    add th; th in solve;;

let HT_ARENA_EXTERNAL = prove
 (`!pc stack a bs ctx cap ptr ws root pins axs vr vectors.
    cap < 2 EXP 29 /\ ht_arena_external pc stack a bs ctx ptr ws root pins axs vr vectors ==>
    ht_reserve_space pc stack a bs ctx cap ptr ws root pins axs vr vectors`,
  let eq=ht_map_expand() in
  let th=ht_map_rebuild (ht_map_solver TRUTH) (rhs(concl eq)) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN ACCEPT_TAC (EQ_MP (SYM eq) th));;

(* The first stage writes to its own VM and the context header.
   Only the return word, not the entire future stack frame, needs
   protection from the VM at this point. *)
let ht_vm_external = new_definition
 `ht_vm_external pc stack a bs ctx ptr ws root pins axs vr vectors l d r <=>
    let vm = ht_arena_vm_writes l d r in
    let both = CONS (ctx,512) vm in
    ALLPAIRS nonoverlapping
      [(ctx,60*2 EXP 30); (word_sub (word pc) (word 515),26621);
       (stack,8); (a,LENGTH(bs:byte list)); (ptr,2*LENGTH(ws:int16 list))] vm /\
    (!k. k < 3 ==> ALL (nonoverlapping (FST(axs k),2 * LENGTH(SND(axs k):int16 list))) vm) /\
    ht_pins_clear root pins both /\ ht_td_vector_clear vr vectors both`;;

let HT_MAP_CLEAR = prove
 (`!pc stack a bs ctx ptr ws root pins axs vr vectors l d r.
    ht_arena_external pc stack a bs ctx ptr ws root pins axs vr vectors /\
    ht_vm_external pc stack a bs ctx ptr ws root pins axs vr vectors l d r ==>
    ht_arena_clear pc stack a bs ctx ptr ws root pins axs vr vectors
      (CONS (ctx,512) (ht_arena_vm_writes l d r))`,
  let ass = ASSUME(lhs(concl(SPEC_ALL ht_vm_external))) in
  let facts = REWRITE_RULE[ht_vm_external;LET_DEF;LET_END_DEF;ht_arena_vm_writes;
          ALLPAIRS;ALL;HT_MAP_THREE] ass in
  let solve=ht_map_solver facts in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ht_arena_clear;ht_arena_vm_writes;ht_reserve_region;
    HT_TYPED_LENGTH;HT_START_DATA_LENGTH;fst HT_STARTUP_EXEC;ALLPAIRS;ALL;HT_MAP_THREE] THEN
  W(fun (_,t) -> let th=DISCH (concl ht_map_capacity) (ht_map_rebuild solve t) in
    ACCEPT_TAC(MP (INST [`0`,`cap:num`] th) (EQT_ELIM(NUM_REDUCE_CONV `0 < 2 EXP 29`)))));;

let ht_mapped_initial = new_definition
 `ht_mapped_initial ip r l d s a bs ctx cfg ra ptr ws root pins axs vr vectors <=>
    let vm = ht_arena_vm_writes l d r in
    let both = CONS (ctx,512) vm in
    nonoverlapping (ctx,512) (word ip,920) /\
    nonoverlapping (ctx,512) (cfg,96) /\
    ALL (nonoverlapping (word ip,LENGTH ht_reserve_mc)) vm /\
    ALL (nonoverlapping (cfg,96)) vm /\
    ALL (nonoverlapping (word(ip+920),LENGTH ht_scale_relay_mc)) both /\
    ht_vm_external ((ip+920)+579) (word(r+24)) a bs ctx ptr ws root pins axs vr vectors l d r /\
    bytes_loaded s (word ip) ht_reserve_mc /\
    bytes_loaded s (word(ip+920)) ht_scale_relay_mc /\
    ht_reserve_args cfg ptr ws root pins axs vr vectors s /\
    ht_reserve_empty ((ip+920)+579) (word(r+24)) ra a bs ctx ptr ws root pins axs vr vectors s`;;

let HT_MAPPED_INITIAL = prove
 (`!ip r l d s a bs ctx cfg ra ptr ws root pins axs vr vectors.
    ht_mapped_initial ip r l d s a bs ctx cfg ra ptr ws root pins axs vr vectors /\
    ht_arena_external ((ip+920)+579) (word(r+24)) a bs ctx ptr ws root pins axs vr vectors ==>
    ht_arena_initial ip r l d s a bs ctx cfg ra ptr ws root pins axs vr vectors`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_mapped_initial;ht_arena_initial;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HT_MAP_CLEAR THEN ASM_REWRITE_TAC[]);;

let ht_mapped_view = new_definition
 `ht_mapped_view pc ip r ra gs bs buf s <=>
    ?extra l d t f n a ctx cfg ptr ws root pins axs vr vectors.
      rq_native_entry pc r l d t f n gs
        (CONS (ht_echo_edge bs extra) (CONS buf (ht_scale_files (read memory s) ptr ws axs vectors))) s /\
      ht_echo_image (rq_decode_row (word t) (read memory s)) /\
      read RBX s = a /\ read R12 s = word(LENGTH (APPEND (bs:byte list) extra)) /\
      read R13 s = ctx /\ read RBP s = cfg /\ rq_get (read memory s) (r+16) = word ip /\
      ht_mapped_initial ip r l d s a (APPEND bs extra) ctx cfg ra ptr ws root pins axs vr vectors /\
      ht_arena_external ((ip+920)+579) (word(r+24)) a (APPEND bs extra) ctx ptr ws root pins axs vr vectors`;;

let ht_mapped_entry = new_definition
 `ht_mapped_entry pc ip r ra gs bs s <=>
    ht_mapped_view pc ip r ra gs bs (ht_sheet val 2 bs) s`;;

let HT_MAPPED_ENTRY = prove
 (`!pc ip r ra gs bs s.
    ht_mapped_entry pc ip r ra gs bs s ==> ht_arena_entry pc ip r ra gs bs s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ht_mapped_entry;ht_mapped_view;ht_arena_entry] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
    [`extra:byte list`;`l:num`;`d:num`;`t:num`;`f:num`;`n:num`;`a:int64`;`ctx:int64`;`cfg:int64`;
     `ptr:int64`;`ws:int16 list`;`root:int64`;`pins:((int64#byte list)#(int64#int16 list)#int64#int16 list)list`;
     `axs:num->int64#int16 list`;`vr:int64`;`vectors:(int64#int16 list)list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HT_MAPPED_INITIAL; MATCH_MP_TAC HT_ARENA_EXTERNAL] THEN
  ASM_REWRITE_TAC[HT_ARENA_CAP]);;
