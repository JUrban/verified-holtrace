"""Make the common-record shortcut part of the frame checker."""
from wide import once


def specialize(root):
    p = root/"proof"
    once(root/"src/drive.S", "call .Ldrive_start+25720+17", "call .Ldrive_start+191")
    once(root/"src/frame.S", ".org 87,0x90", '.incbin "build/late.bin"')
    once(root/"Makefile", "build/frame-byte.o: src/frame.S |", "build/frame-byte.o: src/frame.S build/late.bin |")
    once(root/"Makefile", "-DHT_STARTUP -DHT_THP -o build/typed-start ",
         "-DHT_STARTUP -DHT_THP -DHT_HINT_SCAN -o build/typed-start ")
    once(root/"Makefile", "-DHT_STARTUP -o build/typed-start-base ",
         "-DHT_STARTUP -DHT_HINT_SCAN -o build/typed-start-base ")
    once(p/"frame.ml", 'needs "../../proof/record.ml";;',
         'needs "../../proof/record.ml";;\nneeds "../../proof/late_bytes.ml";;')
    once(p/"frame.ml", "replicate 0x90 38", "map (dest_small_numeral o rand) (dest_list(rhs(concl ht_late_mc)))")
    once(p/"typed_program.ml", "0xe8;0x53;0x64;", "0xe8;0x89;0x00;")
    once(p/"typed_drive.ml", "then 25720 else 25737", "then 25720 else 191")
    once(root/"scripts/export-modules.py", "0xe8;0x53;0x64;", "0xe8;0x89;0x00;")
    once(root/"scripts/export-modules.py", "then 25720 else 25737", "then 25720 else 191")

    # Route to the store or the declaration hook, preserving both return slots.
    once(p/"typed_dispatch.ml", "let ht_td_landing =",
         'needs "../../proof/late_code.ml";;\n\n'+(p/"late_hook.ml").read_text()+
         '\nlet HT_LATE_CODE = BYTES_LOADED_SUBPROGRAM_RULE ht_typeddrive_mc ht_late_mc 191;;\n\nlet ht_td_landing =')
    once(p/"typed_dispatch.ml", "read RIP s = word(pc+18763) /\\ read RSP s",
         "ht_late_at pc (val(c:byte)) (read (memory :> bytes64 (word_add ctx (word 392))) s) s /\\ read RSP s")
    once(p/"typed_dispatch.ml", "tag;fresh;left] HT_TD_HOOK) THEN\n  ANTS_TAC THENL [ASM_REWRITE_TAC[];",
         """`val(c:byte)`;fresh;left] HT_LATE_HOOK) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_LATE_CODE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REWRITE_RULE[DIMINDEX_8;ARITH] (ISPEC `c:byte` VAL_BOUND)];""")
    once(p/"typed_transition.ml", "read RIP s = word(pc+18763) /\\ read RDX s",
         "ht_late_at pc (val c) (read (memory :> bytes64 (word_add (FST layout) (word 392))) s) s /\\ read RDX s")
    for name in ("typed_companion", "typed_subset", "typed_type_slot", "typed_cstate"):
        a = "  FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP HT_TD_OPEN) THEN"
        once(p/(name+".ml"), a, a+"""
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ARITH] o MATCH_MP HT_LATE_SLOW) THEN
  SUBGOAL_THEN `read RIP s = word(pc+18763)` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN""")
    a = "  FIRST_ASSUM (ASSUME_TAC o (fun h -> EQ_MP h (ASSUME `ht_td_law req`)) o MATCH_MP HT_TD_LAW) THEN"
    once(p/"typed_law.ml", a, a+"""
  SUBGOAL_THEN `read RIP s = word(pc+18763)` ASSUME_TAC THENL
   [FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP HT_LATE_SLOW) THEN ASM_REWRITE_TAC[ARITH] THEN
    FIRST_ASSUM (fun h -> FIRST_ASSUM (fun k ->
      ASSUME_TAC(CONJUNCT1(MATCH_MP HT_TG_STATUS (CONJ h k))))) THEN
    FIRST_ASSUM (fun h -> FIRST_ASSUM (MP_TAC o EQ_MP h)) THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC;ALL_TAC] THEN""")

    # The selector consumes the tag store and the carry-dependent branch.
    path = p/"typed_pick.ml"
    once(path, 'needs "../../proof/typed_forward.ml";;', 'needs "../../proof/late_forward.ml";;')
    for r in ("s", "t"):
        once(path, f"read RIP {r} = ht_outer_select (pc+15185) (val c) (~(fresh = word 0))",
             f"read RIP {r} = ht_late_select pc (val c) fresh")
    once(path, "fresh] HT_TD_FORWARD) THEN", """fresh] HT_LATE_FORWARD) THEN
  FIRST_ASSUM (ASSUME_TAC o MATCH_MP HT_LATE_CODE o REWRITE_RULE[ASSUME `ht_drive_mc = ht_typeddrive_mc`]) THEN
  SUBGOAL_THEN (vsubst [ht_at_ctx,`ctx:int64`]
    `nonoverlapping (word(pc+191):int64,38) (word_add ctx (word 400),8)`) ASSUME_TAC THENL
   [MATCH_MP_TAC HT_LATE_CLEAR THEN ASM_REWRITE_TAC[];ALL_TAC] THEN""")
    for name in ("typed_defclaim", "typed_c", "typed_user", "typed_x", "typed_decl"):
        once(p/(name+".ml"), "ht_outer_select;", "ht_late_select;ht_late_hit;ht_outer_select;")
    for name in ("typed_decl", "typed_const"):
        path = p/(name+".ml")
        text = path.read_text().replace("ht_export_route", "ht_late_decl_route")
        path.write_text(text.replace("ht_export_call", "ht_late_decl_call"))
    path = p/"typed_decl.ml"
    once(path, 'needs "../../proof/typed_import.ml";;', 'needs "../../proof/late_decl.ml";;')
    once(path, "HT_EXPORT_GATE)", "HT_LATE_DECL_GATE)")
    once(path, "STRIP_TAC THEN ASM_REWRITE_TAC[ht_late_decl_route;ht_late_decl_call;FST;SND]",
         """ASM_CASES_TAC `val(c:byte) = 101` THEN ASM_REWRITE_TAC[ARITH] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ht_late_decl_route;ht_late_decl_call;FST;SND;ARITH]""")
    once(p/"typed_const.ml", "ht_late_decl_call;FST;SND;", "ht_late_decl_call;FST;SND;ARITH;")
    path = p/"typed_requeue.ml"
    once(path, 'needs "../../proof/typed_inner.ml";;', 'needs "../../proof/late_inner.ml";;')
    once(path, "ht_export_route u pc stack ctx (SOME(c,xs,more)) s", "ht_late_route u pc stack ctx c xs more s")
    once(path, """ASM_REWRITE_TAC[ht_export_route;ht_export_call;FST;SND;ht_outer_select;HT_OUTER_C_OFFSET] THEN
    ASM_CASES_TAC `val(c:byte) = 116` THEN ASM_SIMP_TAC[HT_OUTER_C_OFFSET]""",
         """ASM_CASES_TAC `val(c:byte) = 116` THENL
     [SUBGOAL_THEN `fresh:int64 = word 0` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      ASM_REWRITE_TAC[ht_late_route;ht_late_hit;ht_late_select;ht_i_call;ht_tail_span;ARITH];
      ASM_REWRITE_TAC[ht_late_route;ht_late_hit;ht_late_select;ht_export_route;ht_export_call;
        FST;SND;ht_outer_select;HT_OUTER_C_OFFSET]]""")
    once(p/"typed_normal.ml", "HT_TD_REGULAR)", "HT_LATE_REGULAR)")
    once(root/"scripts/prove.sh", "HT_FRAME_SUBROUTINE;",
         "HT_FRAME_SUBROUTINE;HT_LATE_PROBE;HT_LATE_STORE;HT_LATE_HOOK;HT_LATE_DECL_GATE;HT_LATE_FORWARD;")
    # Like HT_TD_REGULAR, the internal rule is parameterized by job.
    # Exported machine theorems must still pass direct closure checks.
    once(root/"scripts/prove.sh", "HT_TD_REGULAR;", "HT_TD_REGULAR;HT_LATE_REGULAR;")
