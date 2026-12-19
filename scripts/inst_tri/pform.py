import sympy as sp
A=sp.Matrix([[-5,2,1],[0,-4,1],[0,0,-3]])
a,b,c,d,e,f=sp.symbols('a b c d e f')   # X = [[a,b,c],[b,d,e],[c,e,f]]
X=sp.Matrix([[a,b,c],[b,d,e],[c,e,f]])
ps=sp.symbols('p0:6'); P=sp.Matrix([[ps[0],ps[1],ps[2]],[ps[1],ps[3],ps[4]],[ps[2],ps[4],ps[5]]])
s=sp.solve([(A*P+P*A.T+X)[i,j] for i in range(3) for j in range(i,3)],ps,dict=True)[0]
for k in range(6): print(ps[k],"=",sp.factor(s[ps[k]]))
