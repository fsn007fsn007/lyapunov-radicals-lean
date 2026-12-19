import sympy as sp, pickle
x,y,z,lam=sp.symbols('x y z lam')
A,ph,den,facs,lb,Pz=pickle.load(open('../inst_tri/tri.pkl','rb'))
g=[sp.diff(ph,t) for t in (x,y,z)]
e1=sp.expand((g[0]-x*g[2]).subs(z,1)); e2=sp.expand((g[1]-y*g[2]).subs(z,1)); e3=sp.expand((ph-lam*(x**2+y**2+1)**2).subs(z,1))
s=lambda p: str(p).replace('**','^')
open('sys.sing','w').write(f"""ring r=0,(x,y,lam),dp;
option(redSB);
ideal I = {s(e1)}, {s(e2)}, {s(e3)};
ideal E = eliminate(I, x*y);
print(E);
poly g = E[1];
write(":w elim.txt", g);
matrix T = lift(I, g);
write(":w cof1.txt", T[1,1]); write(":w cof2.txt", T[2,1]); write(":w cof3.txt", T[3,1]);
print(size(T[1,1])); print(size(T[2,1])); print(size(T[3,1]));
print(deg(T[1,1])); print(deg(T[2,1])); print(deg(T[3,1]));
quit;
""")
print("f9 =",Pz.as_expr())
open('f9.txt','w').write(str(Pz.as_expr()))
pickle.dump((e1,e2,e3),open('eqs.pkl','wb'))
