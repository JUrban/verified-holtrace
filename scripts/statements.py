"""Specialize the two-file proof for a statements-only first file.

Run inside the private --sheet tree. The ordinary reader remains available
there for the compatibility theorem. The proof files still use the original
inference and witness checks in both the general and the streaming programs.
"""
import re


def once(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError(f"{path}: expected one occurrence of {old!r}")
    path.write_text(text.replace(old, new))


def specialize(root):
    proof = root/"proof"
    # Instantiate the occurrence/count and history arguments on the
    # smaller reader state. Only the first file changes initial state.
    once(proof/"two_files.ml", '../proof/request_reader.ml', '../proof/statement_reader.ml')
    for name in ("two_files.ml", "request_count.ml"):
        once(proof/name, 'ht_full_initial', 'ht_statement_start')
    path = proof/"two_files.ml"
    state = "ht_entry list#type list#term list#"
    old = state+"(term list#term)list#(num list)list#ht_request"
    path.write_text(path.read_text().replace(old, state+"num"))
    # reader_table uses ordinary lists in its specification and skew
    # binary random access lists at execution. Keep its proof-file half.
    table = proof/"reader_table.ml"
    before, sep, _ = table.read_text().partition("let ht_block_fold =")
    if not sep:
        raise ValueError("missing indexed goals reader")
    table.write_text(before+'needs "../../proof/statement_table.ml";;\n')

    names = {
        "ht_read_spec": "ht_read_statements",
        "ht_spec_step": "ht_statement_step",
        "ht_spec_prefix": "ht_statement_prefix",
        "ht_spec_fold": "ht_statement_fold",
        "ht_spec_end": "ht_statement_end",
        "HT_COLLECT_STEP": "HT_STATEMENT_COLLECT",
        "HT_READ_GOALS_SIGNATURE": "HT_READ_STATEMENTS_SIGNATURE",
        "HT_READ_GOALS_X": "HT_READ_STATEMENTS_X",
        "ht_nonstandard": "ht_statement_request",
        "ht_same_language": "ht_statement_language",
        "ht_request_positions": "ht_statement_positions",
        "ht_requests_proved": "ht_statements_proved",
        "ht_goals_return": "ht_statements_return",
        "HT_GOALS_FLAT_MACHINE": "HT_STATEMENTS_MACHINE",
    }
    pattern = re.compile(r'\b('+'|'.join(names)+r')\b')
    for path in proof.glob("*.ml"):
        if path.name in ("request_reader.ml", "statement_reader.ml", "reader_local.ml",
                          "rq_source.ml"):
            continue
        text = path.read_text()
        changed = pattern.sub(lambda m: names[m[0]], text)
        if changed != text:
            path.write_text(changed)
    # The strict reader's local validation equations have no place in
    # the statements table. Neither table may overrun its proved layout.
    stream = proof/"echo_program.ml"
    once(stream, 'needs "../../proof/reader_local.ml";;\n', '')
    once(stream, 'ht_sheet_rules @ ht_local_rules @', 'ht_sheet_rules @')
    once(stream, 'Array.length code <> 9637', 'Array.length code <> 6938')
    general = proof/"rq_program.ml"
    once(general, '  if Array.length code <> 9318 || fst procs.(0) <> 6 ||',
         '  if Array.length code <> 9181 then failwith "unexpected statements program length";\n'
         '  let code = Array.append code (Array.make (9318 - Array.length code) (0,0,0)) in\n'
         '  if fst procs.(0) <> 6 ||')
    once(root/"scripts/prove.sh", "HT_BLOCK_STEP;HT_BLOCK_READER;",
         "HT_STATEMENT_TERM;HT_STATEMENT_PROJECT;HT_STATEMENT_INDEX;"
         "HT_STATEMENT_RUN;HT_STATEMENT_END;HT_STATEMENT_READER;")
    once(root/"scripts/prove.sh", "HT_GOALS_FLAT_MACHINE",
         "HT_STATEMENT_COMPATIBLE;HT_STATEMENTS_MACHINE")
    once(root/"scripts/prove.sh", 'print_endline "HOLTRACE_GOALS_CHECKED"',
         'print_endline "HOLTRACE_STATEMENTS_CHECKED"')
    once(root/"scripts/prove.sh", "marker=HOLTRACE_GOALS_CHECKED",
         "marker=HOLTRACE_STATEMENTS_CHECKED")
