(* The task equations identify a subset operator by its index. Tie
   its spelling to that index using three ordinary syntax records in
   the checked appendix. The representation constant on the third
   line can only have a domain headed by the pinned operator. *)
needs "../../proof/scale_gate.ml";;

let ht_probe_tail = new_recursive_definition num_RECURSION
 `(ht_probe_tail 0 xs = ht_symbol xs) /\
  (ht_probe_tail (SUC n) xs =
    if xs = [] \/ ~(HD xs = 45) then NONE else
    ht_bind (ht_read_mag (TL xs)) (\p. ht_probe_tail n (SND p)))`;;

let ht_probe_head = new_definition
 `ht_probe_head line n <=>
    ~(line = []) /\ HD line = 98 /\
    ht_bind (ht_read_mag (TL line)) (\q. ht_probe_tail (FST q) (SND q)) = SOME n`;;

let ht_probe = new_recursive_definition list_RECURSION
 `(ht_probe [] n r <=> F) /\
  (ht_probe (CONS line lines) n r <=>
    (~(lines = []) /\ HD lines = [98;50;45;49;45;50;32;102;117;110] /\
     ~(TL lines = []) /\ HD(TL lines) = APPEND [99;45;49;32] (ht_text r) /\
     ht_probe_head line n) \/ ht_probe lines n r)`;;

let ht_probe_entry = new_recursive_definition ht_entry_RECURSION
 `(ht_probe_entry lines (HDefine n t) <=> F) /\
  (ht_probe_entry lines (HSubset n k a r vs p) <=>
     ~(n = "bool") /\ ~(n = "fun") /\ ~(n = "ind") /\
     ~(r = "") /\ ~(r = "=") /\ ~(r = "@") /\ ht_probe lines n r)`;;

let ht_probe_guard = new_definition
 `ht_probe_guard lines src g plan <=>
    ht_wt g /\ typeof g = Bool /\ ht_closed_rhs g /\
    ALL (\d. ht_anchor_named d \/ ht_probe_entry lines d) plan /\
    ALL (\d. MEM d plan) src /\
    ALL (\n. MEM n (MAP FST (ht_symbols plan))) ht_axiom_names /\
    ht_standard_meanings plan /\ LENGTH plan < 2 EXP 64`;;

let HT_PROBE_EVAL = prove
 (`ht_probe_tail n xs =
    if n = 0 then ht_symbol xs else
    if xs = [] \/ ~(HD xs = 45) then NONE else
    ht_bind (ht_read_mag (TL xs)) (\p. ht_probe_tail (n - 1) (SND p))`,
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN REWRITE_TAC[ht_probe_tail;NOT_SUC;SUC_SUB1]);;
