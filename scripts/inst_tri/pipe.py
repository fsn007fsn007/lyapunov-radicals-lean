import sympy as sp, pickle, json
from collections import Counter
x,y,z,lam=sp.symbols('x y z lam')
A=sp.Matrix([[-5,2,1],[0,-4,1],[0,0,-3]]); idx=[(i,j) for i in range(3) for j in range(i,3)]
def solveP(X):
    ps=sp.symbols('p0:6'); P=sp.zeros(3)
    for k,(i,j) in enumerate(idx): P[i,j]=ps[k]; P[j,i]=ps[k]
    s=sp.solve([(A*P+P*A.T+X)[i,j] for (i,j) in idx],ps,dict=True)[0]; return P.subs(s)
def E(i,j):
    M=sp.zeros(3); M[i,j]=1; M[j,i]=1; return M
B=[E(i,j) for i,j in idx]; Ps=[solveP(b) for b in B]
K=sp.Matrix(6,6,lambda a,b:((Ps[a]*B[b]).trace()+(Ps[b]*B[a]).trace())/2)
print("K PD:",all(K[:k,:k].det()>0 for k in range(1,7)))
v=sp.Matrix([x,y,z]); phi=sp.expand((solveP(v*v.T)*(v*v.T)).trace())
den=sp.lcm([sp.fraction(sp.together(t))[1] for t in sp.Add.make_args(phi)]); ph=sp.expand(phi*den); print("den",den,"phi*den",ph)
g=[sp.diff(ph,t) for t in (x,y,z)]
e1=sp.expand((g[0]-x*g[2]).subs(z,1)); e2=sp.expand((g[1]-y*g[2]).subs(z,1)); e3=sp.expand((ph-lam*(x**2+y**2+1)**2).subs(z,1))
Rl=sp.resultant(sp.resultant(e1,e2,y),sp.resultant(e1,e3,y),x)
facs=[f for f,m in sp.factor_list(Rl,lam)[1]]
print("factor degrees",[sp.degree(f,lam) for f in facs])
import numpy as np
from scipy.optimize import minimize
fn=sp.lambdify((x,y,z),ph,'numpy'); best=(0,None)
for s in range(100):
    r=minimize(lambda w:-fn(*(w/np.linalg.norm(w))),np.random.randn(3),method='BFGS',options={'gtol':1e-14})
    if -r.fun>best[0]: best=(-r.fun,r.x/np.linalg.norm(r.x))
print("numeric max scaled",best[0],"at",best[1])
w=best[1]; w=w/w[np.argmax(abs(w))]
v0=[sp.Rational(round(t*10**6),10**6) for t in w]
lb=sp.nsimplify(ph.subs(dict(zip((x,y,z),v0))))/(sum(t**2 for t in v0))**2
print("lb",sp.N(lb,15))
for f in facs:
    P=sp.Poly(f,lam); print("deg",P.degree(),"roots>=lb",[sp.N(q,15) for q in P.real_roots() if q>=lb],"#real",len(P.real_roots()))
bq=sp.expand(ph.subs(z,0)); eb=sp.expand((x*sp.diff(bq,y)-y*sp.diff(bq,x)).subs(y,1)); gb=sp.expand((bq-lam*(x**2+1)**2).subs(y,1))
zr=sp.Poly(sp.resultant(eb,gb,x),lam).real_roots(); print("z=0 crit values",[sp.N(q,10) for q in zr],"and",bq.subs({x:1,y:0}),"all<lb",all(q<lb for q in zr) and bq.subs({x:1,y:0})<lb)
print("max point has z!=0 component?",best[1])
f9=[f for f in facs if sp.degree(f,lam)==9][0]; c,Pz=sp.Poly(f9,lam).primitive()
disc=sp.discriminant(Pz.as_expr(),lam); types=Counter(); ex={}
for p in sp.primerange(3,600):
    if Pz.LC()%p==0 or disc%p==0: continue
    t=tuple(sorted([sp.degree(gq,lam) for gq,m in sp.factor_list(Pz.as_expr(),lam,modulus=p)[1] for _ in range(m)],reverse=True)); types[t]+=1; ex.setdefault(t,p)
print({str(k):(v,ex[k]) for k,v in types.items()})
pickle.dump((A,ph,den,facs,lb,Pz),open('tri.pkl','wb'))
