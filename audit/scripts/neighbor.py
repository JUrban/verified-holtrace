"""Specialize the mask checker for locality in the two large dictionaries."""
from near import once


def machine(root):
    for name in ("apply", "abs", "lintern"):
        p = root/"src"/(name+".S")
        text = once(p.read_text(), "build/bindcode.bin", "build/near.bin")
        if name == "apply":
            text = once(text, "    je .Lreject", "    jne .Lgood\n    ret\n.Lgood:")
            text = once(text, ".Lreject:\n    ret\n", "")
        p.write_text(text)
    path = root/"src/project.S"
    path.write_text(once(path.read_text(), ".-123", ".-161"))
    path = root/"Makefile"
    text = path.read_text()
    for name in ("apply", "abs", "lintern"):
        a = text.index("build/"+name+".o:")
        b = text.index("build/"+("rawlintern.bin:" if name=="lintern" else name+".so:"), a)
        if name == "lintern":
            b = text.index("build/close.o:", b)
        text = text[:a]+text[a:b].replace("build/bindcode.bin","build/near.bin")+text[b:]
    text = once(text, "tail -c 123 $@", "tail -c 161 $@")
    text = once(text, "skip=332 count=374", "skip=332 count=412")
    text = once(text, "src/wrap.S src/layout.h build/payload$(1).bin",
                "$(4) src/layout.h build/payload$(1).bin build/emitcode.bin")
    for x, body, opcode in zip("abcdqef", ("tyvar", "constructor", "constant", "variable",
                                         "qvar", "extendcomb", "extendabs"), (97,98,99,100,100,101,102)):
        template = "near_wrap" if x in "ef" else "wrap"
        text = once(text, f"wrap_payload,{x},{body},{opcode})",
                    f"wrap_payload,{x},{body.removeprefix('extend')},{opcode},src/{template}.S)")
    path.write_text(text)


def proof(root):
    p = root/"proof"

    def edit(name, *changes):
        path = p/(name+".ml")
        src = path.read_text()
        for old, new in changes:
            src = once(src, old, new)
        path.write_text(src)

    for name in ("apply", "comb", "abs", "result", "declaration", "atom",
                 "variable", "qvar", "constant", "abstraction", "extend",
                 "stores", "wrapterm", "wrapd", "wrapq", "emit"):
        path = p/(name+".ml")
        s = path.read_text().replace("ht_hash cap", "ht_term_hash cap")
        s = s.replace("ht_hash dc", "ht_term_hash dc").replace("HT_HASH_BOUND", "HT_TERM_HASH_BOUND")
        if name in ("apply", "abs"):
            s = s.replace("ht_bind_mc", "ht_near_mc").replace("HT_BIND_SUBROUTINE", "HT_TERM_PAIR")
        path.write_text(s)

    edit("apply", ('needs "../../proof/app.ml";;', 'needs "../../proof/app.ml";;\nneeds "../../proof/term_hash.ml";;'),
         ("0xe8;0x66;", "0xe8;0x8c;"), ("0x74;0x60;","0x75;0x01;0xc3;"),
         ("  @ [0xc3]\n",""), ("HT_APPLY_EXEC,113", "HT_APPLY_EXEC,151"),
         ("`pc + 113`", "`pc + 151`"), ("HT_APPLY_EXEC,35", "HT_APPLY_EXEC,36"),
         ("`pc + 35`", "`pc + 36`"),
         ("  X86_STEPS_TAC HT_APPLY_EXEC [7;8;9;10;11]", """  SUBGOAL_THEN `~(val(ht_pack 2 i j) < 2 EXP 63)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_UPPER_PACK THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;ALL_TAC] THEN
  X86_STEPS_TAC HT_APPLY_EXEC [7;8;9;10;11]"""))
    edit("comb", ("0xe8;0xec;0x00;", "0xe8;0x12;0x01;"),
         ("HT_COMB_EXEC,247", "HT_COMB_EXEC,285"), ("`pc + 247`", "`pc + 285`"))
    edit("abs", ("0xe8;0xc9;", "0xe8;0xef;"),
         ("HT_ABS_EXEC,212", "HT_ABS_EXEC,250"), ("`pc + 212`", "`pc + 250`"),
         ("  X86_SUBROUTINE_SIM_TAC\n   (ht_abs_mc,HT_ABS_EXEC,135", """  SUBGOAL_THEN `~(val(ht_pack 3 (SUC i) j) < 2 EXP 63)` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_UPPER_PACK THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (ht_abs_mc,HT_ABS_EXEC,135"""))
    edit("atom", ("ht_key names types nodes k tm /\\", "ht_key names types nodes k tm /\\ val k < 2 EXP 63 /\\"),
         ("HT_BIND_SUBROUTINE", "HT_TERM_ATOM"))
    edit("variable", ("  X86_SUBROUTINE_SIM_TAC\n   (code,exec,96", """  SUBGOAL_THEN `val(ht_pack 0 id typeid) < 2 EXP 63` ASSUME_TAC THENL
   [MATCH_MP_TAC HT_LOWER_PACK THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X86_SUBROUTINE_SIM_TAC
   (code,exec,96"""))
    edit("primitive", ("typeof tm = ft)`;;", "typeof tm = ft /\\ val(read RAX s) < 2 EXP 63)`;;"),
         ("    BOOL_CASES_TAC `sel:bool` THEN REWRITE_TAC[typeof]]);;",
          """    CONJ_TAC THENL [BOOL_CASES_TAC `sel:bool` THEN REWRITE_TAC[typeof];
      MATCH_MP_TAC HT_LOWER_PACK THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]]);;"""))
    edit("inst_view", ("!cap base tbl ks s t writes.", "!hash cap base tbl ks s t writes."),
         ("ht_dictionary (ht_hash cap) cap base tbl", "ht_dictionary hash cap base tbl"),
         ("[`ht_hash cap`;`cap:num`;", "[`hash:int64->num`;`cap:num`;"),
         ("ht_dictionary (ht_hash cap) cap base heads", "ht_dictionary (ht_term_hash cap) cap base heads"))
    for name in ("lintern", "mask_append", "mask_store"):
        path = p/(name+".ml")
        s = path.read_text().replace("ht_hash cap", "ht_near cap").replace("HT_HASH_BOUND", "HT_NEAR_BOUND")
        s = s.replace("ht_bind_mc", "ht_near_mc").replace("HT_BIND_GENERAL", "HT_NEAR_GENERAL")
        if name == "lintern":
            s = 'needs "../../proof/near_probe.ml";;\n'+s
        path.write_text(s)
    edit("mask_code", ("  @ replicate 0x90 38);;", ");;"))

    wrappers(root)
    path = root/"scripts/prove.sh"
    path.write_text(once(path.read_text(), "HT_MAJOR_PACK;HT_NEAR_GENERAL;",
                         "HT_MAJOR_PACK;HT_NEAR_GENERAL;HT_TERM_PAIR;HT_TERM_ATOM;HT_WRAPE;HT_WRAPF;"))


def wrappers(root):
    p = root/"proof"
    path = p/"dispatch.ml"
    s = path.read_text()
    a, b = s.index("let ht_wrape_mc ="), s.index("let ht_dispatch_mc =")
    path.write_text(s[:a]+(p/"near_code.ml").read_text()+"\n"+s[b:])
    path = p/"wrapterm.ml"
    s = path.read_text()
    path.write_text(s[:s.index("let ht_wrap_binary_tac ")]+(p/"near_wrapper.ml").read_text())
