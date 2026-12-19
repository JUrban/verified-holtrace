"""Use the shared reference decoder in the e/f wrappers only."""
from wide import once


def specialize(root):
    once(root/"Makefile", "build/argscode.bin build/applycode.bin: build/%code.bin: build/%.o",
         "build/argscode.bin: build/fast_args.o\n\tobjcopy -O binary -j .text $< $@\n"
         "build/applycode.bin: build/apply.o")
    # Keep args.o in the proof build. Its theorem supplies the contract,
    # including the calling convention expected by both consumers.
    once(root/"Makefile", "check: build/typed build/bijtheorem.so",
         "check: build/args.o build/typed build/bijtheorem.so")
    once(root/"Makefile", "-DHT_NEAR_PROFILE -DHT_SAMPLE", "-DHT_NEAR_PROFILE -DHT_HINT_SCAN -DHT_SAMPLE")
    for name in ("comb", "abs"):
        path = root/"proof"/(name+".ml")
        once(path, "let ht_"+("combine" if name == "comb" else "abs")+"_mc =",
             'needs "../../proof/fast_args.ml";;\n\nlet ht_'+("combine" if name == "comb" else "abs")+"_mc =")
        once(path, "concl ht_args_mc", "concl ht_fast_args_mc")
        once(path, ",ht_args_mc,", ",ht_fast_args_mc,")
        once(path, "HT_ARGS_SUBROUTINE)", "HT_FAST_ARGS)")
    once(root/"scripts/prove.sh", "HT_LATE_FORWARD;",
         "HT_LATE_FORWARD;HT_OPERAND_SUBROUTINE;HT_FAST_ARGS;")
