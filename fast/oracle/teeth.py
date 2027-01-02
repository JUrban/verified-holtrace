"""Do these tools notice a broken kernel? Breaks the code in one place at a time and runs them until one complains.
teeth.py [THREADS=3] [NAME..]      kernel and tables: step.c, gen.py, fuzzo.py, oracle.py; goal.h: goaldiff.py, axfix.py; window: window.py"""
import subprocess,os,sys,shutil,tempfile,re
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); U=H+'/..'; src=open(U+'/model/mutants.py').read(); ns={}; exec(src[src.index('M={'):src.index("Z=(")],ns)
STEP=dict(ns['M'])                                       # the rules: the list of ../model/mutants.py
TAB={ # kdefs.h: definitions, type definitions, tables
'const_type':('NEED(tmatch(KM[x].cty - 1, y), "type of a constant");',''),
'const_lvl':('KM[x].cty && KLV[y] <= KTD, "constant"','KM[x].cty, "constant"'),
'tmatch_var':('if (v->st == KST) return v->m == t;\n    v->st','v->st'),
'tmatch_op':('if (x->op != y->op) return 0;\n  k32 n = x->n & ~PERS_;\n  for','k32 n = x->n & ~PERS_;\n  for'),
'def_twice':('!KM[x].cty && x != N_EQ','x != N_EQ'),
'def_open':('NEED(r >= NB && !kopen(r, 0), "closed definition");','NEED(r >= NB, "closed definition");'),
'def_nursery':('NEED(r >= NB && !kopen(r, 0), "closed definition");','NEED(!kopen(r, 0), "closed definition");'),
'def_tyvars':('NEED(n == KNTV, "type variables of a definition");',''),
'tdef_hyp':('!L->h && !L->r && NK(L->l)','!L->r && NK(L->l)'),
'tdef_eqn':('!L->h && !L->r && NK(L->l)','!L->h && NK(L->l)'),
'tdef_open':('NEED(P >= NB && !kopen(P, 0), "closed type definition");',''),
'tdef_samename':('a != r && T < KNTY','T < KNTY'),
'tdef_abs_defined':('!KM[a].cty && !KM[r].cty','!KM[r].cty'),
'tdef_rep_defined':('!KM[a].cty && !KM[r].cty','!KM[a].cty'),
'tdef_level':('KM[op].lvl == KTD + 1 && KM[op].arity','KM[op].arity'),
'tdef_newtype':('NEED(y->op == 2 * op && n == KNTV, "new type");',''),
'tdef_funs':('NEED(isfun(f1, t, T) && isfun(f2, T, t), "types of a type definition");',''),
'tdef2_P':('PA(n) == D->P && NK(n->b)','NK(n->b)'),
'tdef2_v':('iseq(r, &u, &v) && v == n->b','iseq(r, &u, &v)'),
'tdef2_var':('NK(r) == KVAR && PK(n) == KCOMB','PK(n) == KCOMB'),
'tdef2_same':('q2->b == r &&','1 &&'),
'tdef2_name':('NA(PA(n)) == D->abs','1'),
'tdef2_type1':('KNT[PA(n)] == KM[D->abs].cty - 1','1'),
'vars_order':('NEED(KLV[ty] > KVLV || (KLV[ty] == KVLV && key > KVKEY) || !KNV, "order of variables");',''),
'vars_lvl':('bit < 64 && KLV[ty] <= KTD','bit < 64'),
'ax_bool':('x >= NB && KNT[x] == N_BOOL && KNAX','x >= NB && KNAX'),
}
TAB.update({
'names_order':('NEED(i == NFIX || nmcmp(i - 1, i) < 0, "order of names");',''),
'names_fixed':('for (k32 j = 0; j < NFIX; j++) NEED(nmcmp(j, i), "fixed name again");',''),
'names_nolvl':('NEED(!q[1] || q[2], "type operator without definition");',''),
'names_fixed_text':('!memcmp(KM[i].p, fix[i], KM[i].len) &&',''),
'names_fixed_far':('q[1] == far[i] &&',''),
'types_order':('NEED(o > 0, "order of types");',''),
'types_order_eq':('NEED(o > 0, "order of types");','NEED(o >= 0, "order of types");'),
'types_args':('for (k32 j = 0; !o && j < c && j < pn; j++) o = q[j] > pa[j] ? 1 : q[j] < pa[j] ? -1 : 0;','if (!o) o = 1;'),
'types_arity':('NEED(KM[nm].arity, "type operator");',''),
'types_first':('else NEED(op == 2 * N_BOOL, "first type");',''),
'types_tv':('tv |= KY[a].n >> 31;',''),
'types_lv':('if (KLV[a] > lv) lv = KLV[a];',''),
'type_eq':('NEED(KY[eqty].op == 4 && KY[A].op == 2 * N_A + 1 && isfun(B, A, 0), "type of =");',''),
'type_sel':('NEED(KY[selty].op == 4 && KY[selty].a1 == A && isfun(P, A, 0), "type of @");',''),
'end_ops':('&& ops == KTD, "end");',', "end");'),
'tdef_order':('NEED(nmcmp(KY[u].op >> 1, KY[v].op >> 1) < 0, "order of type variables");',''),
'tdef_tyvar_in':('NEED(in, "type variable");',''),
'tdef_isvar':('NEED(KY[v].op & 1, "type variable");',''),
})
GOAL={
'pin_const':("if (c == 'c') GNEED(a == N_EQ || a == N_SEL || (GPIN[a] & 1), \"constant\");",""),
'pin_type':("GNEED(y.op == 2 * N_BOOL || y.op == 2 * N_FUN || y.op == 2 * N_IND || (GPIN[y.op / 2] & 2),\n            \"type operator\");",""),
'pin_shared':("(GPIN[y.op / 2] & 2)","GPIN[y.op / 2]"),
'pin_shared2':("(GPIN[a] & 1), \"constant\"","GPIN[a], \"constant\""),
'def_rhs':("i < KNDEF && tmeq(q->b, KDF[i].rhs)","i < KNDEF"),
'def_type':("GNEED(eqat(l->a, dt) && tyeq(GN[l->b].ty, dt), \"types of a definition\");",""),
'def_name':("GN[l->b].a == b, \"definition\"","1, \"definition\""),
'tdef_rty':("KTDF[i].rep == y && tyeq(t, KTDF[i].rty)","KTDF[i].rep == y"),
'tdef_absrep':("KTDF[i].abs == x && KTDF[i].rep == y &&",""),
'tdef_P':("tyeq(t, KTDF[i].rty) &&\n                tmeq(a, KTDF[i].P)","tyeq(t, KTDF[i].rty)"),
'x_axiom':("GNEED(i < KNAX, \"it asks for more than one theorem\");",""),
'hyps':("GNEED(KFINAL != ~0u && !KT[KFINAL].h, \"the theorem has hypotheses\");",""),
'goal_r':("tmeq(q->b, K->r) &&",""),
'goal_l':("tmeq(GN[q->a].b, K->l) &&","1 &&"),
'goal_eq':("eqat(GN[q->a].a, KNT[K->l]),","1,"),
'goal_noeq':("if (!K->r) GNEED(tmeq(GGOAL, K->l), \"another theorem was proved\");","if (!K->r) ;"),
'tmeq_type':("return x->a == NA(t) && tyeq(x->ty, KNT[t]);","return x->a == NA(t);"),
'tmeq_name':("return x->a == NA(t) && tyeq(x->ty, KNT[t]);","return tyeq(x->ty, KNT[t]);"),
'tmeq_kind':("if (x->k != NK(t)) return 0;","if (x->k != NK(t) && (x->k > 2 || NK(t) > 2)) return 0;"),
'tmeq_binder':("} else if (x->k == KABS) {\n      if (!tmeq(x->a, NA(t))) return 0;","} else if (x->k == KABS) {"),
'tyeq_args':("return 0;\n  return 1;\n}\nstatic int tmeq","return 1;\n  return 1;\n}\nstatic int tmeq"),
'ax_pin':("if (c == 'c' && !(NA(t) == N_EQ || NA(t) == N_SEL || (GPIN[NA(t)] & 1))) return 0;",""),
'ax_any':("if (!ok) {\n      fprintf(stderr, \"axiom: \");","if (0) {\n      fprintf(stderr, \"axiom: \");"),
'ax_onedef':("if (!axtm(&s, KDF[i].rhs) || *s) {","if (0) {"),
'a_line_list':("GNEED(gname(']') == KY[v].op >> 1, \"type variables of a type definition\");","gname(']');"),
'a_line_end':("      }\n      geol();\n      GPIN[o]","      }\n      gskip();\n      GPIN[o]"),
}
W={ # the window
'kmore_slides':('kappend(&WP, &KPEND);\n  NEED','kslide(&WP, &KP, &KPEND);\n  NEED'),
'more_no_reserve':('if (__builtin_expect(KPEND - KP < (long)n + KMIN, 0)) kmore(n);','if (__builtin_expect(KPEND - KP < (long)n, 0)) kmore(n);'),
'more_nothing':('if (__builtin_expect(KPEND - KP < (long)n + KMIN, 0)) kmore(n);',';'),
'more_no_need':('kappend(&WP, &KPEND);\n  NEED((long)n <= KPEND - KP, "steps");','kappend(&WP, &KPEND);'),
'append_offset':('  w->off += 4 * n;\n',''),
'append_left':('  w->left -= n;\n','  w->left -= n + (w->left > n);\n'),
'slide_no_move':('  memmove(w->buf, *p, 4 * r);\n',''),
'slide_late':('if (KPEND - KP < KMIN && WP.left) kslide(&WP, &KP, &KPEND);','if (KP == KPEND && WP.left) kslide(&WP, &KP, &KPEND);'),
'step_end':('NEED(KP <= KPEND && KR <= KREND && KB <= KBEND, "end of a section");',''),
'end_any':('NEED(KP == KPEND && !WP.left && KFINAL == ~0u && ops == KTD, "end");','NEED(KFINAL == ~0u && ops == KTD, "end");'),
'end_window':('NEED(KP == KPEND && !WP.left && KFINAL','NEED((KP == KPEND || WP.left) && KFINAL'),
'prefetch_need':('NEED(n <= KFEND - KF, "prefetch");',''),
'prefetch_append':('while (n > KFEND - KF && WF.left) kappend(&WF, &KFEND);',''),
}

def sh(c,**k): return subprocess.run(c,shell=True,capture_output=True,text=True,**k).stdout
def one(n,kind,M):
    a,b=M[n]; d=T+'/'+n; os.makedirs(d); hit=0
    for f in ('kern.h','kdefs.h','goal.h','chk.c'):
        s=open(U+'/'+f).read(); k=s.count(a); assert k<2,(n,f,k); hit+=k; open(d+'/'+f,'w').write(s.replace(a,b))
    if hit!=1: return n,'the text to change is not there'
    r=''; py=sys.executable; cc='gcc -O1 -march=native -w '
    if kind in('step','tab'):
        subprocess.run(cc+'-I%s -o %s/step %s/step.c'%(d,d,H),shell=True,check=True); g='grep -m1 -E "VIOL|Error"'
        if kind=='step': subprocess.run(cc+'-I%s -o %s/fuzzo %s/fuzzo.c'%(d,d,T),shell=True,check=True)
        for s in range(1,6):
            if kind=='step': r=sh('%s %s/model/tables.py %d %d %s/t.ls; (timeout 60 %s/fuzzo %s/t.ls %d 120000 3>&1 1>/dev/null) | timeout 300 %s %s/oracle.py %s 2>&1|'%(py,U,s,1+s%3,d,d,d,s,py,H,n)+g)
            if r: break
            for c in ('%s/step %s/prime.ls %d 12 2>/dev/null | timeout 300 %s %s/oracle.py %s 2>&1|'%(d,U,s,py,H,n),'%s %s/gen.py %d 1500 wild 2>/dev/null | %s/step - %d 0 2>/dev/null | timeout 300 %s %s/oracle.py -b %s 2>&1|'%(py,H,s,d,s,py,H,n),'%s %s/gen.py %d 150 clean 2>/dev/null | %s/step - %d 20 2>/dev/null | timeout 300 %s %s/oracle.py -b %s 2>&1|'%(py,H,s,d,s,py,H,n)):
                r=r or sh(c+g)
            if r: break
    else:
        for o,x in (('chk',''),('chk64','-DKWIN=64u'),('chkall',"-DKWIN='(1u<<30)'")): subprocess.run(cc+'%s -o %s/%s %s/chk.c'%(x,d,o,d),shell=True,check=True)
        shutil.copy(T+'/step0',d+'/step'); e=dict(os.environ,BIN=d)
        if kind=='window': r=sh('%s %s/window.py quick first | grep -m1 WRONG'%(py,H),env=e)
        else:
            for s in range(1,6):
                for c in ('goaldiff.py %d 150'%(s*1000+len(n)),'goaldiff.py %d 60 %s/prime.ls'%(s*1000+len(n),U),'axfix.py %d 150'%s): r=r or sh('%s %s/%s | grep -m1 ACCEPTED'%(py,H,c),env=e,cwd=d)
                if r: break
    shutil.rmtree(d); return n,'caught: '+r.strip()[:110] if r else 'NOT CAUGHT'
if __name__=='__main__':
    T=tempfile.mkdtemp(prefix='teeth-'); subprocess.run('gcc -O2 -march=native -w -I%s -o %s/step0 %s/step.c'%(U,T,H),shell=True,check=True); subprocess.run([sys.executable,H+'/fuzzo.py',T+'/fuzzo.c'],check=True); a=sys.argv[1:]; th=int(a.pop(0)) if a and a[0].isdigit() else 3
    jobs=[(n,k,M) for k,M in (('window',W),('goal',GOAL),('tab',TAB),('step',STEP)) for n in M if not a or n in a or k in a]; c=0
    with ThreadPoolExecutor(th) as ex:
        for n,r in ex.map(lambda j:one(*j),jobs): print(n,r,flush=True); c+=r.startswith('caught')
    print(c,'of',len(jobs),'caught'); shutil.rmtree(T)
