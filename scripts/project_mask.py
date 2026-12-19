"""Specialize the projection loop to the 744-byte direct-append path."""
import re


def replace(src, old, new):
    if src.count(old) != 1:
        raise ValueError(f"Expected a single match for {old!r}")
    return src.replace(old, new)


def loop_source(name, src):
    if name == "project":
        src = src[:src.index("let ht_project_mc =")] + src[src.index("let ht_project_saved ="):]
        src = replace(src, 'needs "../../proof/close_verify.ml";;',
                      'needs "../../proof/mask_verify.ml";;\nneeds "../../proof/mask_emit.ml";;')
        src = replace(src, "if tag = 1 then word(pc+226)", "if tag = 1 then word(pc+238)")
    if name == "project_nodes":
        src = src[:src.index("let HT_PROJECT_CALL =")] + src[src.index("let ht_project_publish_spec ="):]
        src = replace(src, "read RDX s = word_zx mask)", "read RDX s = word_zx (word_or mask (word(2 EXP 31))))")
        src = replace(src, "(3--11)", "(3--12)")
        src = replace(src, "ASM_REWRITE_TAC[ht_pack] THEN CONV_TAC WORD_RULE",
                      "ASM_REWRITE_TAC[ht_pack;HT_MERGE_ZX;ARITH_RULE `2 EXP 31 = 2147483648`] THEN CONV_TAC WORD_RULE")
        src = replace(src, "word(pc+231)", "word(pc+(if i = 0 then 326 else 295))")
        pub = src.index("let HT_PROJECT_PUBLISH =")
        src = src[:pub] + replace(src[pub:], "X86_STEPS_TAC HT_PROJECT_EXEC [1;2] THEN ASM_CASES_TAC", "ASM_CASES_TAC")
    # These are instruction offsets relative to the project entry point.
    offset = {"208": 216, "226": 234, "255": 314, "259": 318, "267": 326, "273": 332}
    src = re.sub(r"\bpc\+(208|226|255|259|267|273)\b",
                 lambda m: "pc+"+str(offset[m.group(1)]), src)
    src = src.replace("HT_PROJECT_EXEC", "HT_MPROJECT_EXEC").replace("ht_project_mc", "ht_mproject_mc")
    for old, new in (("ht_close_mc", "ht_mclose_mc"), ("ht_close_place", "ht_mclose_place"),
                     ("HT_CLOSE_EXEC", "HT_MCLOSE_EXEC"), ("HT_CLOSE_SUBROUTINE", "HT_MCLOSE_SUBROUTINE"),
                     ("HT_CLOSE_READ", "HT_MCLOSE_READ"), ("ht_lstore", "ht_mstore"),
                     ("ht_lmasks", "ht_mmasks"), ("ht_loutput", "ht_moutput"),
                     ("HT_LOUTPUT_EXTEND", "HT_MOUTPUT_EXTEND"), ("ht_free_mask", "ht_proj_mask")):
        src = src.replace(old, new)
    if name == "project_cache":
        src = src[:src.index("let HT_LSTORE_EXTEND =")].rstrip()+"\n"
    if name == "project_bind":
        src = replace(src, "HT_MPROJECT_EXEC,273", "HT_MPROJECT_EXEC,332")
        src = replace(src, "read RIP s = word(pc+234)", "ht_mchoice pc (read RDX s) (read RIP s)")
        src = replace(src, "(!j u. nodes j u ==> ns j u) /\\", """(!j u. nodes j u ==> ns j u) /\\
            (!j u. ns j u /\\ ht_plain_local u ==> ?i. nodes i u) /\\""")
        src = replace(src, "  SUBGOAL_THEN `?j.", """  SUBGOAL_THEN `!j:num. !u. ns j u /\\ ht_plain_local u ==> ?i:num. nodes i u` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_MOUTPUT_CLOSE THEN MAP_EVERY EXISTS_TAC
      [`ht_localize u []`;`i:num`;`Var x ty`;`0`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?j.""")
    if name in ("project_bind", "project_pair", "project_prepare"):
        src = src.replace("[ht_project_staged]", "[ht_project_staged;HT_MCHOICE_INIT]")
    if name == "project_pair":
        src = replace(src, "    REWRITE_TAC[ht_lkey] THEN MAP_EVERY", """    CONJ_TAC THENL [MATCH_ACCEPT_TAC HT_MOUTPUT_SAME;ALL_TAC] THEN
    REWRITE_TAC[ht_lkey] THEN MAP_EVERY""")
    if name == "projection_keep":
        src = replace(src, "ht_cache old nodes cache used s /\\\n      ht_mstore",
                      "ht_cache old nodes cache used s /\\ ht_plain_prefix old nodes used /\\\n      ht_mstore")
        src = replace(src, "    MATCH_MP_TAC HT_LSTORE_EXTEND",
                      """    MATCH_MP_TAC HT_PLAIN_EXTEND THEN EXISTS_TAC `old:num->term->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HT_MSTORE_EXTEND""")
    if name == "projection_boot":
        src = replace(src, "HT_CACHE_EMPTY;", "HT_PLAIN_PREFIX_EMPTY;HT_CACHE_EMPTY;")
    if name == "simage":
        src = replace(src, "proof/free_mask.ml", "proof/project_filter.ml")
        src = replace(src, "BIT_WORD_AND_ALT;HT_MASK_BIT", "BIT_WORD_AND_ALT;HT_PROJ_MASK_BIT;HT_MASK_BIT")
    return src


def specialize(root):
    # Keep close.o available to the original subroutine proofs. Only the
    # alternate project bytes feed the caller and the linked image.
    path = root/"Makefile"
    src = path.read_text()
    a, b = src.index("build/project.o:"), src.index("build/mask_close.o:")
    path.write_text(src[:a]+"""build/project.o: build/mask_project.o build/rawclose.bin
	cp $< $@
build/rawproject.bin: build/project.o build/mask_project.bin
	objcopy -O binary -j .text $< $@
	cmp $@ build/mask_project.bin
"""+src[b:])

    proof = root/"proof"
    (proof/"project_step.ml").write_text((proof/"mask_step.ml").read_text())
    for name in (
        "project", "project_nodes", "project_cache", "project_bind",
        "project_pair", "project_prepare", "project_loop", "project_return",
        "projection_keep", "projection_boot", "alpha", "alpha_return",
        "alpha_result", "cached_link", "inst_view", "precache", "refl_result",
        "sdecode", "sframe", "simage", "soperand", "srun", "ssite",
        "sstore", "stable_s", "stable_t", "tstore",
    ):
        path = proof/(name+".ml")
        path.write_text(loop_source(name, path.read_text()))
    # Include the outer cache loop in the audit of the closed call interface.
    path = root/"scripts/prove.sh"
    path.write_text(replace(path.read_text(), "HT_MCLOSE_JOIN;HT_MCLOSE_SUBROUTINE;",
                            "HT_MCLOSE_JOIN;HT_MCLOSE_SUBROUTINE;HT_PROJECT_SUBROUTINE;"
                            "HT_PROJECT_STEP;HT_PROJECTION_OPEN;HT_PROJECTION_SAVE;"))
