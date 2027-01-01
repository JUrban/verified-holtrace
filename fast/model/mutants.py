"""Is the fuzzer strong enough? Breaks the kernel in one place at a time, and runs fuzz.c on it until it finds a
violation.   mutants.py [NAME..]   By the second reader."""
import subprocess,os,shutil,sys,tempfile
from concurrent.futures import ThreadPoolExecutor
M={
'nocapture_off':("static __attribute__((noinline)) int nocapture(void) {","static __attribute__((noinline)) int nocapture(void) {return 1;"),
'nocap_no_value_of_binder':("if (x->st == KST && x->m != v) return 0;\n    for","for"),
'nocap_no_kfree':("if (BD[j] != v && kfree(v, VM[(*N_(BD[j])).b].m)) return 0;",";"),
'buildin_no_BT':("(a->bl | BT)","(a->bl)"),
'buildin_no_abl':("(a->bl | BT)","(BT)"),
'walkvar_no_BT':("BT |= (*N_(t)).bl;\n    bad","bad"),
'valof_no_BT':("BT |= a->bl;\n  bound","bound"),
'gwalk_no_BT':("BT |= b->bl;\n        bound","bound"),
'gwalk_no_kfree':("if (kfree(f->w, t)) return 0;",";"),
'gwalk_no_fw':("if (f->w == t) return 0;",";"),
'gwalk_no_d':("if (!TI && p == t && !(a->bl & (BV | d))) return 1;","if (!TI && p == t && !(a->bl & (BV))) return 1;"),
'kaeq_no_d':("if (p == t && !(a->bl & d)) return 1;","if (p == t) return 1;"),
'tleaf_no_inj':("if (v->st == KST) return v->m == p;\n  v->st = KST;\n  v->m = p;\n  return 1;","return 1;"),
'wset_bad_ws':("if (WN > m && WN == n) {","if (WN > m) {"),
'wset_always':("if (WN > m && WN == n) {","if (WN == n) {"),
'wend_no_WD':("if (!WD && (!area || WS >= HB)) return WS;","if (WS && (!area || WS >= HB)) return WS;"),
'fun_free':('NEED(!kfree(v, e[i]), "free variable")',"(void)0"),
'walkvar_value':("if (__builtin_expect(v->m != t, 0)) bad |= differ(v->m, t);",";"),
'absbl_always':("if (!keep && !kother(s, b, v, 0)) c &= ~b;","c &= ~b;"),
'uni2_no_b':("wset(a);\n  wset(b);","wset(a);"),
'uni2_lem_mp':("else if (hc == 2) H = uni2(H, y->h, ar);","else if (hc == 2) ;"),
'lem_hc1_mp':("H = mp ? uni2(H, t, ar) : t;","H = t;"),
'walkc_var':("bad |= !(a->bl & BV) || v->st != KST || !isterm(v->m, y->l, y->r);","bad |= !(a->bl & BV);"),
'split_var':("return PK(q) == KVAR && (q->bl & BV) && VM[q->b].st == KST && iseqc(VM[q->b].m);","return PK(q) == KVAR;"),
'gwalk_ti_type':("PK(b) == KVAR && PA(a) == PA(b) && tymap(KNT[p], KNT[t])","PK(b) == KVAR && PA(a) == PA(b)"),
'psets_no_copy':("else if (h < HB) {","else if (0) {"),
'mk_persist':('if (area) NEED(b >= NB && (a >= NB), "persistent node");',''),
'kaeq_type':("if (KNT[PA(a)] != KNT[PA(b)]) return 0;",""),
'ded_all':("if (e[i] != q && !(al && kaeq(e[i], q, 0, 0))) wadd(e[i]);","if (e[i] != q && !al) wadd(e[i]);"),
'walkin_binder':("if (__builtin_expect(a->a != b->a, 0)) {","if (0) {"),
'wend_area':("if (!WD && (!area || WS >= HB)) return WS;","if (!WD) return WS;"),
'lem3_drop_prem':("walkc(e[i], y);\n        wset(y->h);","walkc(e[i], y);"),
'lem3_drop_mp':("if (hc == 3) wset(y->h);","if (hc == 3) ;"),
'lem3_first_ws':("WS = t | ONE;\n          WD = 0;\n        } else wadd(t);","WS = t | ONE;\n          WD = 0;\n        }"),
'lems_drop_prem':("GOK(gwalkc(e[i], Y));\n        wset(Y->h);","GOK(gwalkc(e[i], Y));"),
'lems_drop_mp':("GOK(gwalkc(l, y));\n      wset(y->h);","GOK(gwalkc(l, y));"),
'lems_drop_eqmp':("\"equation\");\n        wset(y->h);","\"equation\");"),
'lems_eq_no_l':(" &&\n                 kaeq(l, t, 0, 0)",""),
'tymap_cache_early':("if (x->op & 1) return a == b;","if (x->op & 1) return 1;"),
'kother_env':("if (e->v == t) return 0;\n      return 1;\n    }\n    if (PK(n) == KCOMB) {\n      if (kother","if (e->v == t) return 0;\n      return 0;\n    }\n    if (PK(n) == KCOMB) {\n      if (kother"),
'pairs_no_BT':("BV |= a->bl;\n    BT |= (*N_(t)).bl;","BV |= a->bl;"),
'pass_no_AV':("AV |= (*N_(v)).bl;",";"),
'leaf_no_compare':("if (__builtin_expect((p) != (t), 0)) bad |= differ(p, t); ",";"),
'mp_side':("if (!r) NEED(split(l, &l, &r), \"equation\");\n    walkc(l, y);","if (!r) NEED(split(l, &l, &r), \"equation\");"),
'gwalk_value':("if (v->st == KST) return v->m == t || kaeq(v->m, t, 0, 0);","if (v->st == KST) return 1;"),
'kaeq_leaf':("if (e->v == p || e->w == t) return e->v == p && e->w == t;","if (e->v == p) return e->w == t;"),
'trans_mid':("(a->r == b->l || kaeq(a->r, b->l, 0, 0))","1"),
}
M['tinst_right_side']=("(!L->r || twalk(L->r, r));","(!r || twalk(L->r, r));")           # the hole of 1 January 2027, with the next one
Z=("i - 1 < NC[0] - 1","i < NC[0]")                                                          # node 0 is a reference
H=os.path.dirname(os.path.abspath(__file__)); src=open(H+'/../kern.h').read(); kd=open(H+'/../kdefs.h').read(); W=tempfile.mkdtemp(prefix='mutants-')
for k in range(4): subprocess.run([sys.executable,H+'/tables.py',str(11+k),str(1+(11+k)%6),W+'/%d.ls'%k],check=True)
def one(n):
    a,b=M[n]; d=W+'/'+n; os.makedirs(d); k,q=src,kd
    if a in k: assert k.count(a)==1,(n,k.count(a)); k=k.replace(a,b)
    else: assert q.count(a)==1,n; q=q.replace(a,b)
    if n=='tinst_right_side': assert k.count(Z[0])==1; k=k.replace(*Z)
    open(d+'/kern.h','w').write(k); open(d+'/kdefs.h','w').write(q); open(d+'/fuzz.c','w').write(open(H+'/fuzz.c').read().replace('"../kern.h"','"kern.h"')); subprocess.run('gcc -O1 -march=native -w -o fuzz fuzz.c',shell=True,cwd=d,check=True)
    for s in range(1,13):
        r=subprocess.run([d+'/fuzz',W+'/%d.ls'%(s%4),str(s),'300000'],capture_output=True,text=True)
        if r.returncode: return n,s,r.returncode,r.stdout.split('\n')[0][:90]
    return n,'NOT CAUGHT','',''
c=[0,0]
with ThreadPoolExecutor(10) as ex:
    for r in ex.map(one,sys.argv[1:] or M): print(*r,flush=True); c[r[1]=='NOT CAUGHT']+=1
print('%d caught, %d not caught'%tuple(c)); shutil.rmtree(W)
