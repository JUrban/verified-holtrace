#!/usr/bin/env python3
"""Specialize the driver proof to the executable that accepts slash records.

Run in a separate HOL Light process. The original process proves the
earlier drivers, where the call at offset 49 goes to offset 229. Here it
goes to 14603. Keep both route predicates because the gate hands ordinary
records to 229, and EOF still calls 229 directly.

The drive, drive_loop and drive_verify modules change the route.
With --specified, target and goal_return also use the comparator from
specified.o. Remaining edits select shared lemmas and redirect needs
paths. No inference validator, stream specification or Model is rewritten.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SPECIFIED = sys.argv[1:] == ["--specified"]
if sys.argv[1:] and not SPECIFIED:
    raise SystemExit("usage: export-modules.py [--specified]")
OUT = ROOT / "build" / ("spec-proof" if SPECIFIED else "exp-proof")
NEEDS = re.compile(r'needs "(?:\.\./)+proof/(\w+)\.ml";;')

# Earlier end-to-end proofs instantiate the old call contract. Omit
# these users of the contract, retaining the local lemmas they build on.
STOP = {
    "boot": "ht_prefix_spec",
    "queue_boot": "ht_queue_sound_spec",
    "claim_frame": "ht_eight_prefix_spec",
    "claim_handler": "ht_validators_sound_spec",
    "projection_boot": "ht_link_prefix_spec",
    "inst_link": "ht_i_link_prefix_spec",
    "inst_fallback": "ht_i_prefix_spec",
    "ready_sound": "ht_extended_sound_spec",
    "cached_sound": "ht_caching_sound_spec",
    "cached_code": "ht_cached_code",
    "inference_code": "HT_INFERENCE_SOUND",
    "nine_code": "HT_SUITE_CODE",
    "ten_code": "ht_ten_layout",
}
SKIP = {
    "program": [("HT_PROGRAM_CODE", "ht_check_section")],
    "seven_code": [("HT_SEVEN_CODE", "HT_SEVEN_LENGTH")],
    "eight_code": [("HT_EXTENDED_PROGRAM_CODE", "ht_eight_tail"),
                   ("HT_EIGHT_CODE", "HT_EIGHT_LENGTH")],
}


if SPECIFIED:
    # The new entry proof supplies its own EOF contract. All validators
    # and ordinary record handlers still use the same local proofs.
    STOP.update({
        "goal_return": "ht_target_last_spec",
        "end_check": "ht_claims_eof_spec",
        "claim_loop": "ht_check_fallback_spec",
        "projection_boot": "HT_LINK_FALLBACK",
        "inst_fallback": "ht_i_fallback_spec",
        "export_inner": "ht_ev_inner_spec",
        "export_contract": "ht_ev_contract_spec",
        "export_boot": "ht_ev_init_spec",
        "export_code": "ht_exports_code_spec",
    })
    SKIP.update({
        "end_check": [("ht_end_spec", "HT_END_FRAME")],
        "claim_loop": [("ht_check_eof_spec", "HT_CHECK_DROP_FRAME")],
        "inst_fallback": [("ht_i_eof_spec", "HT_I_DROP")],
    })


def once(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f"missing or ambiguous {before!r}")
    return source.replace(before, after)


def offset(source, name):
    marker = "\nlet " + name + " "
    if source.count(marker) != 1:
        raise ValueError(f"missing or ambiguous binding {name}")
    return source.index(marker) + 1


def section(source, first, last=None):
    return source[offset(source, first):offset(source, last) if last else None]


def specialize(name, source):
    if name == "drive":
        source = once(source, "../drive.o", "../exportdrive.o")
        source = once(source, "0xd9;0xe8;0xaf;0x00;", "0xd9;0xe8;0xd5;0x38;")
        call = section(source, "ht_drive_call", "ht_drive_out")
        call = once(call, "pc + 229", "pc + 14603")
        route = section(source, "ht_drive_route", "HT_RECORD_SPANS")
        start = offset(source, "ht_drive_body_spec")
        body = call + route + source[start:]
        return source[:start] + body.replace("ht_drive_route", "ht_export_route").replace(
            "ht_drive_call", "ht_export_call")
    if name == "drive_loop":
        contract = section(source, "ht_drive_contract", "ht_drive_result")
        loop = source.replace("ht_drive_contract", "ht_export_contract").replace(
            "ht_drive_route", "ht_export_route")
        return once(loop, "let ht_export_contract =", contract + "let ht_export_contract =")
    if name == "drive_verify":
        return source.replace("ht_drive_contract", "ht_export_contract")
    if SPECIFIED and name == "target":
        source = 'needs "../../proof/expect.ml";;\n' + source
        source = once(source, "../target.o", "../specified.o")
        return once(source, "rhs(concl ht_goal_mc)", "rhs(concl ht_expect_mc)")
    if SPECIFIED and name == "goal_return":
        source = once(source, "ht_target_mc ht_goal_mc 69", "ht_target_mc ht_expect_mc 69")
    for first, last in SKIP.get(name, []):
        source = once(source, section(source, first, last), "")
    if name in STOP:
        prefix = source[:offset(source, STOP[name])]
        if name == "nine_code":
            prefix += section(source, "HT_NINE_LENGTH", "HT_NINE_BYTES")
            prefix += section(source, "ht_nine_defs")
        if name == "ten_code":
            prefix += section(source, "ht_ten_defs")
        return prefix
    return source


def main():
    OUT.mkdir(exist_ok=True)
    changed = {}

    def visit(name):
        if name in changed:
            return changed[name]
        filename = name + ".ml"
        original = (ROOT / "proof" / filename).read_text()
        source = specialize(name, original)

        def dependency(match):
            dep = match[1]
            return f'needs "../{OUT.name}/{dep}.ml";;' if visit(dep) else match[0]

        source = NEEDS.sub(dependency, source)
        changed[name] = source != original
        if changed[name]:
            path = OUT / filename
            if not path.exists() or path.read_text() != source:
                path.write_text(source)
        return changed[name]

    if not visit("specified_semantic" if SPECIFIED else "export_semantic"):
        raise ValueError("the export driver was not selected")
    for name in {*STOP, *SKIP, "drive", "drive_loop", "drive_verify"}:
        if not changed.get(name):
            raise ValueError(f"unused specialization for {name}")


if __name__ == "__main__":
    main()
