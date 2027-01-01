# tables for the fuzzer: many variables, few filter bits
import random
import os,sys; sys.path.insert(0,os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from attack import *
seed,bits=int(sys.argv[1]),int(sys.argv[2]); R=random.Random(seed)
BB1=fn(B,B); AB=fn(A,B); H=fn(BB1,B); HA=fn(AB,B); G3=fn(BB1,BB1,B); GA=fn(A,A,B); E4=fn(AB,AB,B)
vs=[(n,t,R.randrange(bits)) for t in (A,B,BB1) for n in 'xyz']+[(n,t,R.randrange(bits)) for t in (AB,BB1,H) for n in 'fk']+[('g',t,R.randrange(bits)) for t in (GA,BB,G3)]+[('h',t,R.randrange(bits)) for t in (HA,H)]
s=Asm(vars=vs,types=[BB1,AB,H,HA,G3,GA,E4,BB]); open(sys.argv[3],'wb').write(s.file())
