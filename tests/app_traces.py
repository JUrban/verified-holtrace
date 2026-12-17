"""Call the linked assembly at every native application declaration.

This instrumentation is a test oracle only. It numbers types by the upstream
structural comparator and provides resolved operands, including opaque types
that are outside the current verified pure grammar.
"""
import hashlib
import os
from pathlib import Path
import subprocess
import sys

src = Path("build/holtrace-20261122")
code = (src / "holtrace-verify.c").read_text()
mark = "  term_new_eval(outputtype,funterm,pointterm);"
assert code.count(mark) == 1
at = code.index("static int type_is_equality")
code = code[:at] + r"""
#define HT_LIMIT (1u<<22)
struct ht_record { uint64_t key, prev; };
extern uint64_t ht_app(const struct ht_record *, uint64_t, uint64_t, uint64_t);
static struct ht_record ht_types[HT_LIMIT];
static unsigned ht_heads[HT_LIMIT], ht_next[HT_LIMIT], ht_used;
static type_ptr ht_representative[HT_LIMIT];
static uint64_t ht_checks;

static uint64_t ht_id(type_ptr t) {
  unsigned h = type2hash(t) & (HT_LIMIT-1);
  for (unsigned i = ht_heads[h]; i; i = ht_next[i])
    if (type_is(t,ht_representative[i])) return i;
  unsigned i = ++ht_used;
  know(i < HT_LIMIT);
  ht_next[i] = ht_heads[h];
  ht_heads[h] = i;
  ht_representative[i] = t;
  return i;
}
""" + code[at:]
code = code.replace(mark, r"""
  type_ptr ft = term2type(funterm), xt = term2type(pointterm), dom, ran;
  know(type_is_fun(ft,&dom,&ran));
  uint64_t f = ht_id(ft), x = ht_id(xt), y = ht_id(outputtype);
  uint64_t key = (UINT64_C(2)<<62) | (ht_id(dom)<<31) | ht_id(ran);
  know(!ht_types[f-1].key || ht_types[f-1].key == key);
  ht_types[f-1].key = key;
  uint64_t i = funterm.pos+1, j = pointterm.pos+1;
  know(i && j && i <= INT32_MAX && j <= INT32_MAX);
  uint64_t fi = (i<<32) | f, xj = (j<<32) | x;
  know(ht_app(ht_types,fi,xj,y) == ((UINT64_C(2)<<62) | (i<<31) | j));
  know(!type_is_funfromto(ft,ft,outputtype) && !ht_app(ht_types,fi,(j<<32)|f,y));
  know(!type_is_funfromto(ft,xt,ft) && !ht_app(ht_types,fi,xj,f));
  ++ht_checks;
""" + mark)
main = code.index("int main(")
end = code.rindex("return 0;")
assert main < end
code = code[:end] + r"""
  printf("applications=%" PRIu64 " negatives=%" PRIu64 " distinct_types=%u\n",
         ht_checks,ht_checks*2,ht_used);
""" + code[end:]
sample = os.getenv("COMB_SAMPLE")
if sample:
    if len(sys.argv) != 2:
        raise ValueError("one trace per sample")
    mark_start = "static void tag_e(const char *s) // Comb\n{"
    assert code.count(mark_start) == 1
    code = code.replace(mark_start, mark_start + "\n  const char *start = s;")
    code = code.replace("  ++ht_checks;", r"""
  know(numtypes <= INT32_MAX && numterms <= INT32_MAX);
  know(s >= start && s-start <= 64 && outputtype.pos < numtypes);
  uint32_t row[] = {numtypes,numterms,outputtype.pos,funterm.pos,pointterm.pos,
                    f,x,y,s-start};
  know(fwrite(row,sizeof row,1,stdout) == 1);
  know(fwrite(start,1,s-start,stdout) == (size_t)(s-start));
  ++ht_checks;
""").replace('  printf("applications=', '  fprintf(stderr,"applications=')
Path("build/app-traces.c").write_text(code)
subprocess.run(["gcc", "-O3", "-fwrapv", "-I", src, "build/app-traces.c", src / "in.c",
                src / "maybesandbox.c", "-Lbuild", "-l:app.so", "-Wl,-rpath,$ORIGIN",
                "-o", "build/app-traces"], check=True)
for path in map(Path, sys.argv[1:]):
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    if sample:
        with path.open("rb") as stream, open(sample,"wb") as out:
            subprocess.run(["taskset", "-c", os.getenv("CPU", "18"), "build/app-traces"],
                           stdin=stream, stdout=out, check=True)
        continue
    with path.open("rb") as stream:
        result = subprocess.run(["taskset", "-c", os.getenv("CPU", "18"), "build/app-traces"],
                                stdin=stream, stdout=subprocess.PIPE, text=True, check=True)
    if not result.stdout.startswith("applications="):
        raise ValueError(f"missing differential report for {path}")
    print(path, digest, result.stdout.strip(), flush=True)
