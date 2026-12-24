"""Specialize the compact chain proof at the offsets in the near interner."""
import re


def once(s, a, b):
    if s.count(a) != 1:
        raise ValueError(f"Expected a single match for {a!r}")
    return s.replace(a, b)


def shared(compact):
    def span(first, after):
        return compact[compact.index("let "+first+" ="):compact.index("let "+after+" =")]

    # The probe starts 35 bytes later. Relative offsets within it agree.
    probe = span("ht_compact_walk_spec", "ht_compact_fail_mc").split("(* The first three")[0]
    probe = re.sub(r"\b(17|30|45|48|74)\b", lambda m: str(int(m[1])+35), probe)
    general = span("ht_compact_general", "HT_BIND_GENERAL")
    general = once(general, "HT_BIND_EXEC [1;2;3;4]", "HT_BIND_EXEC (1--13)")
    a, b = general.index("  RULE_ASSUM_TAC (REWRITE_RULE[HT_COMPACT_HASH;"), general.index("  X86_SUBROUTINE_SIM_TAC")
    general = general[:a]+"""  RULE_ASSUM_TAC (SIMP_RULE[WORD_ZX_ZX;WORD_ZX_TRIVIAL;WORD_SX_TRIVIAL;WORD_SX_ZX;
    MULT_CLAUSES;WORD_VAL;HT_NEAR_CMP;GSYM HT_NEAR_DECODE;VAL_WORD_ZX;WORD_ZX_WORD;
    DIMINDEX_32;DIMINDEX_64;ARITH_RULE `32 <= 64`]) THEN
  let ceq = MATCH_MP (ARITH_RULE `cap < 2 EXP 31 ==> cap < 2 EXP 64`)
                (ASSUME `cap < 2 EXP 31`) in
  RULE_ASSUM_TAC (REWRITE_RULE[MATCH_MP MOD_LT ceq;GSYM ht_near;
    ASSUME `ht_near cap k = (hash:int64->num) k`]) THEN
"""+general[b:]
    general = once(general, "HT_BIND_EXEC,3,ht_compact_fail_mc", "HT_BIND_EXEC,112,ht_compact_fail_mc")
    general = once(general, "`pc + 3`", "`pc + 112`")
    general = re.sub(r"(?:\] 5 THEN|\] 8 THEN|HT_BIND_EXEC \[[0-9;]+\])",
                     lambda m: re.sub(r"\d+", lambda n: str(int(n[0])+9), m[0]), general)
    result = (probe+general).replace("ht_bind_mc", "ht_near_mc").replace("HT_BIND_EXEC", "HT_NEAR_EXEC")
    for suffix in ("WALK", "STORED", "PROBE", "GENERAL"):
        result = result.replace("HT_COMPACT_"+suffix, "HT_NEAR_"+suffix)
    return (result.replace("ht_compact_walk", "ht_near_walk")
                  .replace("ht_compact_probe", "ht_near_probe")
                  .replace("ht_compact_general", "ht_near_general")
                  .replace("ht_hash cap", "ht_near cap").replace("HT_HASH_BOUND", "HT_NEAR_BOUND"))


def generate(root):
    proof = root/"proof"
    body = shared((proof/"compact.ml").read_text())
    (proof/"near_probe.ml").write_text('needs "../../proof/near.ml";;\n\n'+body)
