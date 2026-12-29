(* The primitive recursion equations in the actual numeral pins. *)
needs "../proof/host_num.ml";;

let ht_nat_code th deps =
  let norm = REWRITE_CONV (ht_nat_zero::ht_nat_suc::ht_nat_num::ht_or_code::
                            ht_host_logic @ deps) THENC
             REWRITE_CONV[ht_domain;ht_num_domain] THENC
             ht_lift_conv (HT_EMB_NUM::ht_host_facts) in
  CONV_RULE (RAND_CONV norm) th;;

let ht_nat_bit0_choice = ht_nat_code (ht_nat_raw "BIT0") [];;

let HT_HOST_BIT0_EQ = prove
 (`!(u:ht_cosmos) (d:num->A).
    ht_universe_ok u /\ ht_emb u d ==>
    ht_host_choice u (ht_fmap u d d)
     (\f. f 0 = 0 /\ (!n. f (SUC n) = SUC(SUC(f n)))) = BIT0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (ISPECL [`u:ht_cosmos`;`ht_fmap (u:ht_cosmos) (d:num->A) d`;
    `\f:num->num. f 0 = 0 /\ (!n. f (SUC n) = SUC(SUC(f n)))`] HT_HOST_CHOICE) THEN
  ASM_SIMP_TAC[HT_EMB_FMAP] THEN ANTS_TAC THENL
   [EXISTS_TAC `BIT0` THEN REWRITE_TAC[BIT0;ADD;ADD_SUC];
    SPEC_TAC (`ht_host_choice (u:ht_cosmos) (ht_fmap u (d:num->A) d)
       (\f. f 0 = 0 /\ (!n. f (SUC n) = SUC(SUC(f n))))`,`g:num->num`) THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM;BIT0] THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ADD;ADD_SUC]]);;

let ht_nat_bit0 = SIMP_RULE (HT_HOST_BIT0_EQ::HT_EMB_NUM::ht_host_facts) ht_nat_bit0_choice;;
let ht_nat_bit1 = REWRITE_RULE[prove
 (`(\x. SUC(BIT0 x)) = BIT1`,REWRITE_TAC[FUN_EQ_THM;BIT1;BIT0])]
 (ht_nat_code (ht_nat_raw "BIT1") [ht_nat_bit0]);;

let HT_HOST_BIT0 = GEN_ALL(DISCH ht_host_hyp ht_nat_bit0);;
let HT_HOST_BIT1 = GEN_ALL(DISCH ht_host_hyp ht_nat_bit1);;
