"""Make a private copy of the HOLTrace producer with cheaper bookkeeping."""
from pathlib import Path
import re
import shutil
import sys


def adapt(text, indexed=False):
    # The upstream exporter flushes one buffered channel after each line and
    # times individual dictionary accesses. Only record time at stage boundaries.
    text, n = re.subn(r"^ +dedup_trace_\w+_time := .*Sys\.time\(\);\n", "",
                      text, flags=re.MULTILINE)
    if n != 8:
        raise ValueError(f"unexpected instrumentation ({n} lines)")
    start = text.index("    if !dedup_trace_thm_calls mod")
    text = text[:start] + text[text.index("    result\n", start):]
    if text.count("      trace_flush()") != 1:
        raise ValueError("unexpected flush site")
    text = text.replace("      trace_flush()", "      ()")
    if indexed:
        keys = Path(__file__).with_name("export-keys.ml").read_text()
        terms, thms = keys.split("  let thm_id th =")
        start = text.index("  let term2id =")
        end = text.index("  let dedup_trace_term_calls =", start)
        text = text[:start] + terms + text[end:]
        text = text.replace("  let knownthm th = Hashtbl.mem thm2id th",
                            "  let thm_id th =" + thms)
        text = text.replace("Hashtbl.find thm2id th", "thm_id th")
        text = text.replace("Hashtbl.add thm2id th id", "Hashtbl.add thm2id hc id")
        if text.count("thm_id th") != 4 or text.count("Hashtbl.add thm2id hc id") != 1:
            raise ValueError("unexpected theorem dictionary")
        return '#load "export_cache.cma";;\n' + text

    # Default structural hashes of large terms collide frequently when they
    # agree near the root. Use a deeper bounded hash, keeping structural equality.
    for key in ("term", "thm"):
        name = key.capitalize() + "_keys"
        table = key + "2id"
        source = f"  let {table} = Hashtbl.create 16384"
        if text.count(source) != 1:
            raise ValueError(f"unexpected table {table}")
        text = text.replace(source, f"""
  module {name} = Hashtbl.Make(struct
    type t = {key}
    let equal = (=)
    let hash x = Hashtbl.hash_param 64 220 x
  end)
  let {table} = {name}.create 16384""")
        text = re.sub(r"Hashtbl\.(find|mem|add) "+table+r"\b", name+r".\1 "+table, text)
    return text


if __name__ == "__main__":
    src, dest = map(Path, sys.argv[1:3])
    shutil.copytree(src, dest)
    out = dest/"holtrace_save.ml"
    out.write_text(adapt(out.read_text(), sys.argv[3:] == ['--indexed']))
