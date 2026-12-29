"""Specialize the interner proof to a 77-byte filtered implementation.

The logical identifiers and ht_intern are unchanged. Physical chain
links count eight-byte words instead of sixteen-byte records. The upper
half of each bucket records the residues of all keys on the chain.
"""
from pathlib import Path


def edit(root, name, *steps):
    path = root/"proof"/(name+".ml")
    src = path.read_text()
    for before, after in steps:
        if isinstance(before, tuple):
            start, end = before
            a = src.index("let "+start+" =")
            b = src.index("let "+end+" =", a+1) if end else len(src)
            src = src[:a]+after+src[b:]
        else:
            if src.count(before) != 1:
                raise ValueError(f"{name}: expected exactly one instance of {before}")
            src = src.replace(before, after)
    path.write_text(src.rstrip()+"\n")


def stores(root):
    # Keep search as a list function. Replace the old standalone
    # machine lookup, append and fused routine proofs by compact.ml.
    edit(root, "find", (("HT_FIND_CORE_EXEC", "HT_PAIR_OFFSET"), ""),
         (("HT_FIND_STEP_TAC", None), ""),
         ("CONS (p,ht_head xs)", "CONS (p,2 * ht_head xs)"),
         ("word(ht_head xs)", "word(2 * ht_head xs)"))
    edit(root, "pool", (("HT_DICTIONARY", "HT_BUCKET_CONS"), ""))
    edit(root, "insert", (("ht_insert_mc", "ht_storage"), ""),
         (("HT_INSERT_SUCCESS", None), ""),
         ("proof/pool.ml", "proof/chain_mask.ml"),
         ("word(ht_head (ht_bucket hash ks (hash k)))",
          "word(2 * ht_head (ht_bucket hash ks (hash k)))"))
    p = root/"proof/insert.ml"
    content = p.read_text()
    for i, count in (("d", 3), ("n", 1)):
        orig = f"word(ht_head (ht_bucket hash ks {i}))"
        if content.count(orig) != count:
            raise ValueError(f"unexpected bucket reads for {i}")
        content = content.replace(orig, f"ht_filtered_word (ht_bucket hash ks {i})")
    p.write_text(content)
    edit(root, "intern", (("ht_intern_mc", "ht_intern_result"), ""),
         (("HT_INTERN_SUBROUTINE", "ht_dictionary"), ""),
         (("HT_INTERN_CONTRACT", None), ""),
         ("ht_records;FILTER;ht_head;", "ht_records;FILTER;HT_FILTER_EMPTY;ht_head;"))
    edit(root, "fast", (("ht_fast_mc", None), ""))


def specialize(root):
    import near
    near.generate(root)
    stores(root)
    edit(root, "node", ("LENGTH ks <= cap /\\ cap <= 2 EXP 60",
                        "LENGTH ks <= cap /\\ cap < 2 EXP 31"))
    edit(root, "dag", (("HT_FAST_DAG", None), ""))
    edit(root, "bind",
         (("ht_bind_mc", "HT_BIND_CONTRACT"), 'needs "../../proof/compact.ml";;\n\n'),
         ("cap <= 2 EXP 60", "cap < 2 EXP 31"),
         ("MATCH_MP_TAC HT_INTERN_POST THEN ASM_REWRITE_TAC[];",
          "MATCH_MP_TAC HT_INTERN_POST THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;"))
    edit(root, "hash_mask", ("0x61c88647", "0x61c3c031"), ("DIV (2 EXP 32)", "DIV (2 EXP 36)"),
         ("REWRITE_TAC[ht_hash;ARITH_RULE", """REWRITE_TAC[ht_hash] THEN
  ONCE_REWRITE_TAC[prove (
    `word_and (word_ushr x 36) c:int64 =
     word_and (word_and (word_ushr x 36) (word 268435455)) c`, BITBLAST_TAC)] THEN
  REWRITE_TAC[ARITH_RULE"""))
    edit(root, "typed_seed",
         ("tybase (word 24))) s = word 1", "tybase (word 24))) s = word 2"),
         ("if d = 0 then word 2", "if d = 0 then word 12884901892"),
         ("let HT_TD_SEED_WORDS =", """let HT_COMPACT_SEED = prove
 (`ht_filtered_word [(1,word 1);(0,word 0)] = word 12884901892`,
  REWRITE_TAC[ht_filtered_word;ht_chain_mask;ht_chain_bit;ht_head;SND;FST;ARITH] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV);;

let HT_TD_SEED_WORDS ="""),
         ("ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[ht_head;FST;ARITH]",
          "ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[HT_COMPACT_SEED;HT_FILTER_EMPTY;FST;ARITH]"))
    path = root/"src/typed_launch.c"
    src = path.read_text()
    old = "types->records[1]=(struct ht_record){1,1};\n    types->heads[0]=types->used=2;"
    if src.count(old) != 1:
        raise ValueError("unexpected type seeds")
    path.write_text(src.replace(old, """types->records[1]=(struct ht_record){1,2};
    types->heads[0]=(3ULL<<32)|4;
    types->used=2;"""))
    (root/"src/bind.S").write_bytes((root/"src/compact.S").read_bytes())
    # This isolated tree supports the Fermat proof only. The older
    # machine target requires the standalone unfiltered routines above.
    # Also replay the alternate projection routine. Its object bytes are
    # audited independently until the mask build has a full call theorem.
    with (root/"proof/startup_model.ml").open("a") as out:
        print('\nneeds "../../proof/near_probe.ml";;', file=out)
        print('needs "../../proof/mask_emit.ml";;', file=out)
        print('needs "../outer-proof/mask_verify.ml";;', file=out)
    script = root/"scripts/prove.sh"
    src = script.read_text()
    a = src.index("  machine)\n")
    b = src.index("    ;;\n", a)
    src = src[:a] + '  machine) exit 2\n' + src[b:]
    if src.count("HT_TYPED_MACHINE;") != 1:
        raise ValueError("unexpected typed audit")
    src = src.replace("file=../../proof/typed_model.ml", "file=../../proof/startup_model.ml")
    src = src.replace('ht_check_typed "../typed.bin"; check_axioms();',
                      'ht_check_start (); check_axioms();')
    script.write_text(src.replace("HT_TYPED_MACHINE;", "HT_TYPED_MACHINE;HT_START_MACHINE;"
                                 "HT_START_MODEL_MACHINE;HT_START_ARITH_MACHINE;HT_START_TASK_MACHINE;HT_START_THEN;HT_START_ENTRY;HT_START_RESET;"
                                 "HT_START_PRIME_MACHINE;HT_START_JORDAN_MACHINE;"
                                 "HT_STARTUP;HT_START_FRAME;HT_START_DATA;HT_COMPACT_PROBE;HT_MAPPEND;HT_MCLASSIFY;HT_MEMIT;"
                                 "HT_MCLOSE_INSPECT;HT_MCLOSE_READY;HT_MORIGIN_COMPARE;"
                                 "HT_MCLOSE_JOIN;HT_MCLOSE_SUBROUTINE;"
                                 "HT_MAJOR_PACK;HT_NEAR_GENERAL;HT_COMPACT_WALK;HT_COMPACT_FAIL;HT_COMPACT_GENERAL;HT_BIND_SUBROUTINE;"
                                 "HT_FILTER_MISS;HT_COMPACT_SEED;"))
