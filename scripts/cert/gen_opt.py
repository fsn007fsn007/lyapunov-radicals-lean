import sympy as sp, pickle
x,y,z,t,lam=sp.symbols('x y z t lam')
x0,y0,z0=sp.symbols('x0 y0 z0')
A,ph,den,facs,lb,Pz=pickle.load(open('../inst_tri/tri.pkl','rb'))
sos,(L2,D2)=pickle.load(open('sos.pkl','rb'))
e1,e2,e3=pickle.load(open('eqs.pkl','rb'))
S=lambda p: str(sp.expand(p) if not isinstance(p,str) else p).replace('**','^')
a,b,c,d,e,f=sp.symbols('a b c d e f')
ent={a:'U 0 0',b:'U 0 1',c:'U 0 2',d:'U 1 1',e:'U 1 2',f:'U 2 2'}
def subsU(expr):
    s=str(expr).replace('**','^')
    import re
    return re.sub(r'\b([abcdef])\b',lambda m:'('+ent[sp.Symbol(m.group(1))]+')',s)
# sos of Q (unexpanded)
Qsos=subsU(sos)
# binary SOS
bv=sp.Matrix([x**2,x*y,y**2]); l=L2.T*bv
bsos=' + '.join(f'({D2[k,k]}) * ({S(l[k])})^2' for k in range(3))
phs=S(ph)
f9=sp.sympify(open('f9.txt').read(),locals={'lam':lam})
# direction polynomials
psi=ph-lam*(x**2+y**2+z**2)**2
def dirpoly(var):
    sub={x:x0,y:y0,z:z0}; sub[var]=sub[var]+t
    ex=sp.expand(psi.subs(sub,simultaneous=True))
    P=sp.Poly(ex,t)
    return [S(P.coeff_monomial(t**k)) for k in range(5)]
dirs={str(v):dirpoly(v) for v in (x,y,z)}
cg=sp.Poly(sp.expand(sp.diff(psi,x).subs({x:x0,y:y0,z:z0})),x0)  # sanity
Lc=dict(PH=phs,BSOS=bsos,QSOS=Qsos,F9=S(f9),E1=S(e1),E2=S(e2),E3=S(e3))
pickle.dump((Lc,dirs),open('optdata.pkl','wb'))
print({k:len(v) for k,v in Lc.items()})
print(dirs['x'][1][:200])
