"""Build an unverified comparison reader. Never change the pinned C reference."""
from pathlib import Path
import shutil
import sys
import subprocess
from run import digest

base = Path("build/holtrace-20261122")
blocks = sys.argv[1:] == ["--blocks"]
if sys.argv[1:] and not blocks:
    raise SystemExit("use [--blocks]")
out = Path("build/reference-blocks" if blocks else "build/reference-implicit")
out.mkdir(exist_ok=True)
source = base/"holtrace-verify.c"
if digest(source) != "30bf169e3b25dfda01211e7643b4c980c3ba5224e555a6a7bcc25dc39157a2b0":
    raise ValueError("unexpected upstream reader")
for name in ("Makefile", "vector.h", "in.c", "in.h", "maybesandbox.c", "maybesandbox.h"):
    shutil.copyfile(base/name, out/name)
text = source.read_text()


def once(old, new):
    global text
    if text.count(old)!=1:
        raise ValueError(f"missing expected site {old}")
    text = text.replace(old, new)


# Finishing a rule may allocate terms and types. For a computed claim
# these are permanent. Separate wire slots from the internal vectors.
for kind in (() if blocks else ("type", "term")):
    vector = f"vector_{kind}_ptr"
    slots = f"explicit_{kind}s"
    site = "static vector_num thm2datapos;"
    once(site, f"static {vector} {slots};\n"+site)
    pos = f"subid(&s,num{kind}s)"
    old = f"pos2{kind}({pos})"
    if not text.count(old) or text.count(old)!=text.count(pos):
        raise ValueError("unrecognized wire lookup")
    text = text.replace(old, f"{vector}_read(&{slots},{pos})")
    once(f"      ++num{kind}s;", f"""      {vector}_append(&{slots},pos2{kind}(vector_{kind}_data_len(&{kind}_data_state)-1));
      ++num{kind}s;""")

cases = "\n".join(f"      case '{c}': tag_{c}(s); conclusion = finish_{c}(&hyps); break;"
                  for c in "BEFPRUVZ")
once("  switch(tag) {\n    case 'a': tag_a(s); break;", r"""  if (tag == 'I') {
    if (lastinftag && lastinftag!='C') reject("pending rule");
    static vector_term_ptr hyps;
    term_ptr conclusion;
    tag = *s++;
    switch (tag) {
""" + cases + r"""
      default: reject("invalid implicit rule"); return;
    }
    for (num i=0;i<vector_term_ptr_len(&hyps);++i)
      vector_term_ptr_append(&thmdata,vector_term_ptr_read(&hyps,i));
    vector_term_ptr_empty(&hyps);
    vector_term_ptr_append(&thm2conclusion,conclusion);
    ++numinfs;
    ++numthms;
    vector_num_append(&thm2datapos,vector_term_ptr_len(&thmdata));
    lastinftag = 0;
    return;
  }
  switch(tag) {
    case 'a': tag_a(s); break;""")
once("    case 't': tag_t(s); break;", "    case 't': tag_t(s); lastinftag=0; break;")
once("      if (tag == 'A') ++numtypedefs;", """      if (lastinftag && lastinftag!='C') reject("pending rule");
      if (tag == 'A') ++numtypedefs;""")
once("  verify();", '  verify();\n  if (lastinftag || !numthms) reject("incomplete proof");')
header = r"HOLTrace 1 implicit-1\n"
once(r'in_bytes < 11 || memcmp(in_buf,"HOLTrace 1\n",11)',
     f'in_bytes < 22 || memcmp(in_buf,"{header}",22)')
once("input does not start with HOLTrace 1", "expected HOLTrace 1 implicit-1")
once('fprintf(stderr,"verified %lld bytes', 'fprintf(stderr,"implicit experiment %lld bytes')
if blocks:
    # Each reference must resolve to a non-retired theorem before an
    # inference can look up the conclusion or its hypotheses.
    if text.count("subid(&s,numthms)")!=14:
        raise ValueError("unexpected theorem references")
    text = text.replace("subid(&s,numthms)", "live_thm(&s)")
    site = "static vector_term_ptr thm2conclusion;"
    once(site, site + """
static num live_thm(const char **s) {
    num i=subid(s,numthms);
    if (vector_term_ptr_read(&thm2conclusion,i).pos<0)
        reject("reference to a retired theorem");
    return i;
}""")
    site = "static void handleline(num start,num stop)"
    once(site, Path("benchmark/implicit-block.h").read_text()+"\n"+site)
    site = "  if (tag == 'I') {"
    once(site, """  if (scratch.active && !strchr("IBEFPRUVZt",tag))
    reject("interleaved record in implicit block");
  if (tag == 'I') {
    start_block();""")
    once("tag_t(s); lastinftag=0;", "tag_t(s); finish_block(); lastinftag=0;")
    once("if (lastinftag || !numthms)", "if (scratch.active || lastinftag || !numthms)")
(out/"holtrace-verify.c").write_text(text)
subprocess.run(["make", "-B", "DSECCOMP=", "LIBSECCOMP=", "holtrace-verify"], cwd=out, check=True)
print(digest(out/"holtrace-verify"))
