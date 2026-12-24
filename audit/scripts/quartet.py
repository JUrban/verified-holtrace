"""Place a verified four-byte reader in the argument routine's padding."""
from wide import once


def specialize(root):
    p = root/"proof"
    once(root/"src/fast_args.S", ".org 419,0x90", '.incbin "build/octets-4.bin"')
    once(root/"Makefile", "build/fast_args.o: src/fast_args.S build/operand.bin",
         "build/fast_args.o: src/fast_args.S build/operand.bin build/octets-4.bin")
    once(root/"Makefile", "check: build/args.o build/typed", "check: build/octets-4.o build/args.o build/typed")
    once(root/"src/drive.S", "call .Lrecord", "call .Ldrive_start+1012")
    once(p/"fast_args.ml", "replicate 0x90 144",
         "map (dest_small_numeral o rand) (dest_list(rhs(concl ht_quartet_mc)))")
    once(p/"fast_args.ml", 'needs "../../proof/operand_read.ml";;',
         'needs "../../proof/operand_read.ml";;\nneeds "../../proof/quartet.ml";;')
    once(p/"drive.ml", 'needs "../../proof/frame.ml";;', 'needs "../../proof/quartet.ml";;')
    for name in ("typed_program", "drive"):
        once(p/(name+".ml"), "0xe8;0x6e;0x00;0x00;0x00;", "0xe8;0xd4;0x03;0x00;0x00;")
    for name, prefix, exec_name in (("typed_drive", "td", "HT_TYPEDDRIVE_EXEC"),
                                    ("drive", "drive", "HT_DRIVE_EXEC")):
        path = p/(name+".ml")
        old = r"ensures x86 (\s. ht_"+prefix+"_next a bs pc stack ctx s)"
        once(path, old, old[:-1]+r" /\ ht_quartet_at pc stack s)")
        once(path, "ht_"+prefix+"_next;ALL;", "ht_"+prefix+"_next;REWRITE_RULE[bytes_loaded;fst HT_QUARTET_EXEC] ht_quartet_at;ALL;")
        text = path.read_text()
        start = text.index("  X86_SUBROUTINE_SIM_TAC\n   (ht_", text.index("let HT_"+prefix.upper()+"_BODY ="))
        stop = text.index("  HT_PAIR_STACK_TAC", start)
        once(path, text[start:stop], f"  HT_QUARTET_CALL_TAC {exec_name} THEN\n")

    # The outer-only loop has no invariant for the relocated code. The
    # typed loop uses HT_OUTER_SMALLER and proves its own stronger contract.
    path = p/"outer_loop.ml"
    once(path, path.read_text()[path.read_text().index("let ht_outer_loop_spec ="):], "")
    path = p/"typed_loop.ml"
    once(path, "ctx state_ok keep goal <=>\n", """ctx state_ok keep goal <=>
    (!s a bs st. state_ok a bs st s ==> ht_quartet_at pc stack s) /\\
""")
    once(path, "REWRITE_TAC[ht_td_contract] THEN",
         """REWRITE_TAC[ht_td_contract] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "reader") MP_TAC) THEN""")
    once(path, '  USE_THEN "space" (fun th -> HT_CHAIN_TAC(SPEC `ctx:int64`\n    (MATCH_MP HT_TD_BODY',
         """  USE_THEN "reader" (fun h -> USE_THEN "state" (ASSUME_TAC o MATCH_MP h)) THEN
  USE_THEN "space" (fun th -> HT_CHAIN_TAC(SPEC `ctx:int64`
    (MATCH_MP HT_TD_BODY""")
    path = p/"typed_state.ml"
    once(path, "    ht_drive_mc = ht_typeddrive_mc /\\\n    ht_export_contract",
         r"""    (!a bs tys tms db labels req s. run a bs (tys,tms,db,labels,req) s ==>
       ht_quartet_at pc (word_sub stack (word 24)) s) /\
    ht_drive_mc = ht_typeddrive_mc /\
    ht_export_contract""")
    once(path, 'REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "code")',
         """REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "reader") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "code")""")
    once(path, "REWRITE_TAC[ht_td_contract] THEN REPEAT CONJ_TAC THENL",
         """REWRITE_TAC[ht_td_contract] THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM;ht_td_state] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun h -> USE_THEN "reader" (fun th ->
      ACCEPT_TAC (MATCH_MP th h))) (K ALL_TAC));ALL_TAC] THEN
  REPEAT CONJ_TAC THENL""")
    once(path, "let HT_TD_RECORDS = prove",
         (p/"quartet_link.ml").read_text()+"\nlet HT_TD_RECORDS = prove")
    once(path, "MATCH_MP_TAC HT_TD_COMPOSE THEN ASM_REWRITE_TAC[] THEN",
         """MATCH_MP_TAC HT_TD_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC HT_QUARTET_LIVE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN""")
    once(root/"scripts/prove.sh", "HT_FAST_ARGS;",
         "HT_FAST_ARGS;HT_QUARTET_SUBROUTINE;HT_QUARTET_LIVE;HT_TD_BODY;")
