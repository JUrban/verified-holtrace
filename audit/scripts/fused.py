"""Join the operand reader, type check and store in the application branch."""
from wide import once


def specialize(root):
    p = root/"proof"
    # Restore the four-byte record reader in the otherwise unused tail.
    # The displacement from the driver to that reader must stay fixed.
    src = root/"src/fused.S"
    src.write_text("#define MODE 3\n"+(root/"benchmark/fused.S").read_text())
    once(src, '.incbin "build/fast_args.bin",0,75', '.incbin "build/argscode.bin",0,75')
    once(src, '.incbin "build/operand.bin"', '.incbin "build/argscode.bin",75\n    .org 870,0x90')
    once(root/"Makefile", "wrap_payload,e,comb,101,src/near_wrap.S))",
         "wrap_payload,e,comb,101,src/fused.S))\nbuild/wrape.o: build/near.bin build/appcode.bin build/argscode.bin")
    once(p/"dispatch.ml", 'let ht_wrape_mc = define_assert_from_elf',
         (p/"fused_code.ml").read_text()+'\nlet ht_wrape_mc = define_assert_from_elf')
    once(p/"dispatch.ml", "(ht_near_wrapper_bytes ht_combine_mc)", "ht_fused_bytes")
    once(p/"wrapterm.ml", """let HT_WRAPE = prove
 (ht_wrape_spec,ht_near_wrap_tac ht_wrape_mc HT_WRAPE_EXEC ht_combine_mc HT_COMB_DECLARATION 101);;""",
         (p/"fused.ml").read_text().rstrip())
    once(root/"scripts/prove.sh", "HT_FAST_ARGS;", "HT_FAST_ARGS;HT_FUSED_ARGUMENTS;HT_FUSED_PACK;HT_FUSED_OFFSET;")
