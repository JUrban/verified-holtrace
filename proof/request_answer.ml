needs "../../proof/request_count.ml";;

(* Audit-facing consequence for one or more proof files. Both the number
   and the statements are interpreted from positions in the goals bytes. *)
let ht_requests_proved = new_definition
 `ht_requests_proved gs count <=>
    ht_request_positions gs HAS_SIZE count /\
    ?src ds. ht_same_language gs count src ds /\
             ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
             (!p. ht_nonstandard gs p ==>
                  ht_in_language (ht_shared src ds) p /\
                  ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                              (MAP ht_translate ds) {} (ht_to_view p))`;;
