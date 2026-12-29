(* Block rules for the request runtime. The continuation quantifies
   over every concrete state with the stated registers and memory.
   Flags are local to a block. All four unused callee-save registers
   are propagated along with the native stack pointer. *)
needs "../../proof/rq_x86.ml";;

let rq_at = new_definition
 `rq_at pc ip z stk m e t n h p i k a b x y post <=>
    !s. bytes_loaded s (word pc) rq_runtime_mc /\
        read RIP s = ip /\ read RSP s = stk /\ read memory s = m /\
        read R12 s = FST z /\ read R13 s = FST(SND z) /\
        read R14 s = FST(SND(SND z)) /\ read R15 s = SND(SND(SND z)) /\
        read RDX s = e /\ read R10 s = t /\ read R9 s = n /\
        read RDI s = h /\ read RSI s = p /\ read R11 s = i /\ read R8 s = k /\
        read RAX s = a /\ read RCX s = b /\ read RBX s = x /\ read RBP s = y
        ==> eventually x86 post s`;;

let rq_read_cell = prove
 (`!s off. read (memory :> bytes64 off) s = read (bytes64 off) (read memory s) /\
          read (memory :> bytes16 off) s = read (bytes16 off) (read memory s) /\
          read (memory :> bytes8 off) s = read (bytes8 off) (read memory s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

let rq_simple = [WORD_ADD_0;MULT_CLAUSES;WORD_VAL;rq_read_cell;
  prove (`word_add (a:int64) (word 18446744073709551584) = word_sub a (word 32)`,BITBLAST_TAC);
  prove (`word_add (a:int64) (word 18446744073709551615) = word_sub a (word 1)`,BITBLAST_TAC)];;

(* A previously loaded register can mention a write to an older memory.
   Propagate that register without rewriting inside its saved value. *)
let rq_keep_loads =
  DISCH_THEN(fun th ->
    let m,_ = dest_eq(concl th) in
    let s = repeat rand m in
    let rec read_back tm =
      if not(is_comb tm) then failwith "register changed" else if rand tm = s then REFL tm
      else let eq = COMPONENT_READ_OVER_WRITE_CONV tm in
           TRANS eq (read_back(rhs(concl eq))) in
    let keep fact =
      let a,b = dest_eq(concl fact) in
      if rand a <> s then failwith "skip";
      if not(can (find_term (fun c -> is_const c && fst(dest_const c) = "write")) b)
      then failwith "skip";
      let eq = AP_TERM (rator a) (SYM th) in
      TRANS (TRANS eq (read_back(rhs(concl eq)))) fact in
    ASSUM_LIST (fun facts -> MAP_EVERY ASSUME_TAC (mapfilter keep facts)) THEN MP_TAC th);;

let rq_update =
  NONSELFMODIFYING_STATE_UPDATE_TAC (MATCH_MP bytes_loaded_update (fst RQ_RUNTIME_EXEC)) THEN
  rq_keep_loads THEN ASSUMPTION_STATE_UPDATE_TAC THEN
  DISCH_THEN(fun th ->
    let mth = AP_TERM `read memory` (SYM th) in
    let cv = REWRITE_CONV [WRITE_COMPONENT_COMPOSE] THENC
             DEPTH_CONV COMPONENT_READ_OVER_WRITE_CONV in
    let tm = CONV_RULE (RAND_CONV cv) mth in
    let thl = STATE_UPDATE_NEW_RULE th in
    MP_TAC (end_itlist CONJ (tm::thl)) THEN
    ASSEMBLER_SIMPLIFY_TAC THEN ASM_REWRITE_TAC rq_simple THEN STRIP_TAC);;

let rq_native_step n =
  let name = "s"^string_of_int n in
  X86_BASIC_STEP_TAC (snd RQ_RUNTIME_EXEC) name None THEN
  rq_update THEN DISCARD_STATE_TAC (if n = 1 then "s" else "s"^string_of_int(n-1));;

let rq_entrance = `rq_at pc (word(pc+437)) z stk m e t n h p i k a b x y post`;;

let rq_block_goal start stores =
  let pre = subst [mk_small_numeral start,`437`] rq_entrance in
  let sep u = vsubst [u,`u:int64`] `nonoverlapping (u:int64,8) (word pc,940)` in
  itlist (fun u c -> mk_imp(sep u,c)) stores pre;;

let rq_open_block =
  REPEAT DISCH_TAC THEN REWRITE_TAC[rq_at;ADD_CLAUSES] THEN GEN_TAC THEN STRIP_TAC;;

let rq_regs =
 [`read RSP`;`read memory`;`read RDX`;`read R10`;`read R9`;`read RDI`;`read RSI`;
  `read R11`;`read R8`;`read RAX`;`read RCX`;`read RBX`;`read RBP`];;

let rq_look (asl,g) r =
  let p = mk_comb(r,rand g) in
  tryfind (fun (_,th) -> let a,b = dest_eq(concl th) in
                        if a = p then b else failwith "rq_look") asl;;

let rq_close_block ((asl,g) as gl) =
  let ip = rq_look gl `read RIP` in
  let args = snd(strip_comb rq_entrance) in
  let q = list_mk_comb(`rq_at`,[hd args;ip;el 2 args] @ map (rq_look gl) rq_regs @ [last args]) in
  let th = SPEC (rand g) (REWRITE_RULE[rq_at] (ASSUME q)) in
  (MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) gl;;

let rq_block ip count stores =
  let th = TAC_PROOF(([],rq_block_goal ip stores),
                      rq_open_block THEN MAP_EVERY rq_native_step (1--count) THEN
                      rq_close_block) in
  let q = hd(hyp th) in
  if length(hyp th) <> 1 then failwith "rq_block: open assumptions";
  let seps = fst(splitlist dest_imp (concl th)) in
  GEN_ALL (itlist DISCH seps (DISCH q (UNDISCH_ALL th)));;

let rq_block_specs =
  let push = [`word_sub p (word 8):int64`] and set = [`p:int64`]
  and pop = [`word_add p (word 8):int64`] and put = [`h:int64`;`word_add h (word 8):int64`] in
  let initial = [`word_sub e (word 32):int64`;`word_sub e (word 24):int64`;
                 `word_sub e (word 16):int64`;`word_sub e (word 8):int64`] in
  [0,9,[`word_sub stk (word 8):int64`;`word_sub stk (word 16):int64`];
   24,3,[];33,2,[];38,3,[];51,8,put;79,2,[];84,3,[];97,7,put;
   121,3,[];134,6,initial;167,2,[];176,3,[];192,3,[];205,3,[];218,5,[]] @
  map (fun n -> 242+10*n,2,[]) (0--16) @
  [412,1,[];414,3,[];417,2,[];421,3,[];429,3,[];
   437,4,push;453,3,[];462,4,push;477,2,[];481,3,set;493,2,[];497,3,set;
   509,7,put@pop;536,1,[];538,4,[];554,4,set;
   569,2,[];577,2,[];586,2,[];595,3,pop;
   607,2,[];615,2,[];624,6,pop;645,2,[];653,2,[];662,7,pop;
   691,2,[];699,2,[];707,3,[];720,3,set;732,2,[];740,2,set;752,2,[];760,3,set;
   774,5,push;792,2,[];801,3,[];815,4,set;829,1,[];
   834,2,[];839,2,[];843,2,[];848,3,[];861,8,[`x:int64`;`word_add x (word 8):int64`];
   890,2,[];895,4,[];908,3,pop;924,3,pop];;

let rq_prove_blocks specs =
  map (fun (ip,n,stores) ->
    try ip,rq_block ip n stores
    with Failure e -> failwith ("block "^string_of_int ip^": "^e)) specs;;

let RQ_BLOCK =
  let blocks = rq_prove_blocks rq_block_specs in fun ip -> assoc ip blocks;;
