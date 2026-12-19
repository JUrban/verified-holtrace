"""Specialize the mask classifier and its proofs for marker bit 15."""
from wide import once


def change(path, before, after, count):
    src = path.read_text()
    if src.count(before) != count:
        raise ValueError(f"{path}: expected {count} occurrences of {before!r}")
    path.write_text(src.replace(before, after))


def specialize(root):
    p = root/"proof"
    for src in ("project", "close"):
        once(root/f"src/{src}.S", "bts $31,%edx", "bts $15,%edx")
    once(root/"src/project.S", """    mov $1,%edx
    shl %cl,%edx
#ifdef HT_MASK_PROJECT
.Lclassify:
    /* All lambdas raise bit 31. So do some free variables. */
    test %edx,%edx
    js .Lemit""","""    xor %edx,%edx
    bts %ecx,%edx
#ifdef HT_MASK_PROJECT
.Lclassify:
    /* All lambdas raise bit 15. So do some free variables. */
    bt $15,%edx
    jc .Lemit""")
    # Keep the 31-bit keys and the operand tag test in close unchanged.
    change(p/"mask_code.ml", "0x0f;0xba;0xea;0x1f", "0x0f;0xba;0xea;0x0f", 2)
    once(p/"mask_code.ml", "0x01;0xc6;0xeb;0x12;", "0x01;0xc6;0xeb;0x10;")
    once(p/"mask_code.ml", """0xe6;0x1f;0xba;
   0x01;0x00;0x00;0x00;0xd3;0xe2;0x85;0xd2;0x78;0x2f;""",
         """0xe6;0x1f;0x31;
   0xd2;0x0f;0xab;0xca;0x0f;0xba;0xe2;0x0f;0x72;0x2f;""")
    for name in ("project_filter", "mask_join", "mask_repack", "project_nodes"):
        once(p/(name+".ml"), "word(2 EXP 31)", "word(2 EXP 15)")
    once(p/"project_filter.ml", "n = 31 /\\ ht_has_lam", "n = 15 /\\ ht_has_lam")
    once(p/"project_filter.ml", "31 < 32", "15 < 32")
    for name, count in (("project_filter",3), ("mask_emit",3), ("mask_append",2)):
        change(p/(name+".ml"), "bit 31 (", "bit 15 (", count)
    for name, count in (("project",1), ("project_nodes",2), ("mask_emit",2)):
        change(p/(name+".ml"), "pc+234", "pc+232", count)
    for name in ("mask_repack", "project_nodes"):
        once(p/(name+".ml"), "ARITH_RULE `2 EXP 31 = 2147483648`",
             "ARITH_RULE `2 EXP 31 = 2147483648`; ARITH_RULE `2 EXP 15 = 32768`")
    once(p/"project.ml", "VAL_WORD;DIMINDEX_64;DIMINDEX_8;GSYM (ARITH_RULE `2 EXP 8 = 256`);",
         "VAL_WORD_ZX_GEN;VAL_WORD;DIMINDEX_32;DIMINDEX_64;")
    once(p/"mask_emit.ml", "The sign bit", "Bit 15")
    once(p/"mask_emit.ml", "GSYM MSB_IVAL;DIMINDEX_32;ARITH", "DIMINDEX_32;ARITH")
    once(root/"scripts/prove.sh", "HT_FAST_ARGS;", "HT_FAST_ARGS;HT_MCLASSIFY;HT_PROJECT_VAR;")
