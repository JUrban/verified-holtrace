(* The mask build keeps the incoming ID available for a compound node.
   The atomic interner jump can only submit a bound leaf. *)
needs "../outer-proof/close_terms.ml";;
needs "../../proof/mask_code.ml";;

let ht_mclose_branch = new_definition
 `ht_mclose_branch pc stack ra p i v d (n:int64) fuel (mask:int32) k s <=>
    (if ~bit (val v MOD 32) mask then ht_close_finish stack ra i s
     else if n = word 0 \/ fuel = word 0 then ht_close_finish stack ra (word 0) s
     else read (memory :> bytes64 (word_add p (word 64))) s = word_sub fuel (word 1) /\
       (if 2 <= val(word_ushr k 62:int64) then
          read RIP s = word(pc+84) /\ read RSP s = stack /\ read RDX s = v /\
          read RSI s = i /\ read RAX s = k /\ read R10 s = word_ushr k 62
        else if k = word_shl v 31 then
          read RIP s = word(pc+251) /\ read RSP s = stack /\
          read RSI s = d /\ read RDX s = word 0
        else ht_close_finish stack ra i s))`;;

let ht_mclose_inspect_spec =
 `!pc stack ra p i v d n fuel mask k base masks.
    nonoverlapping (word_add p (word 64),8) (word pc,LENGTH ht_mclose_mc) /\
    nonoverlapping (word_add p (word 64),8) (stack,8) /\
    nonoverlapping (word_add p (word 64),8) (ht_key_addr base i,8)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) ht_mclose_mc /\ read RIP s = word pc /\
          read RSP s = stack /\ read (memory :> bytes64 stack) s = ra /\
          C_ARGUMENTS [p;i;v;d;n] s /\
          read (memory :> bytes64 p) s = base /\
          read (memory :> bytes64 (word_add p (word 32))) s = masks /\
          read (memory :> bytes64 (word_add p (word 64))) s = fuel /\
          read (memory :> bytes32 (word_add masks (word(4 * val i)))) s = mask /\
          read (memory :> bytes64 (ht_key_addr base i)) s = k)
     (ht_mclose_branch pc stack ra p i v d n fuel mask k)
     (ht_close_frame p)`;;


let HT_MCLOSE_INSPECT = prove
 (ht_mclose_inspect_spec,ht_close_inspect_tac HT_MCLOSE_EXEC ht_mclose_branch);;

let ht_mclose_ready = new_definition
 `ht_mclose_ready pc stack ra i j v d n named types nodes t s <=>
    ht_close_finish stack ra (word 0) s \/
    ht_close_finish stack ra i s /\ ht_close v d t = t \/
    (read RIP s = word(pc+251) /\ read RSP s = stack /\
     ~ht_direct_key named (ht_close v d t) /\
     ht_lkey named types nodes (read RSI s) (ht_close v d t) /\
     word_zx (read RDX s) = ht_proj_mask (ht_named_id named) (ht_close v d t)) \/
    (read RIP s = word(pc+84) /\ read RSP s = stack /\
     read RSI s = i /\ read RDX s = word j /\ ~(n:int64 = word 0) /\
     ((?f x a b. t = HApp f x /\ nodes a f /\ nodes b x /\
                 a < 2 EXP 31 /\ b < 2 EXP 31 /\
                 read RAX s = ht_pack 2 a b /\ read R10 s = word 2) \/
      (?ty x a b. t = HLam ty x /\ types a ty /\ nodes b x /\
                  a < 2 EXP 31 /\ b < 2 EXP 31 /\
                  read RAX s = ht_pack 3 a b /\ read R10 s = word 3)))`;;

let ht_mclose_ready_spec =
 `!pc stack ra p i j v d n fuel k named types nodes t s.
    ht_codes named /\ ht_codes types /\ ht_codes nodes /\
    named j v /\ 0 < j /\ j < 2 EXP 31 /\ d < 2 EXP 31 /\
    ht_lkey named types nodes k t /\
    ht_mclose_branch pc stack ra p i (word j) (word d) n fuel
      (ht_proj_mask (ht_named_id named) t) k s
    ==> ht_mclose_ready pc stack ra i j v d n named types nodes t s`;;


let HT_MCLOSE_READY = prove
 (ht_mclose_ready_spec,
  ht_close_ready_tac ht_mclose_branch ht_mclose_ready HT_PROJ_MASK_SKIP
    [ht_proj_mask;ht_direct_key;ht_plain_local;ht_local_ref_DISTINCT]);;
