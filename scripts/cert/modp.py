import sympy as sp, json
lam,Y=sp.symbols('lam Y')
f=sp.Poly(sp.sympify(open('f9.txt').read()),lam); c=f.LC(); n=f.degree()
# monic rescaling g(Y) = c^(n-1) f(Y/c)
g=sp.Poly(sp.expand(c**(n-1)*f.as_expr().subs(lam,Y/c)),Y)
assert g.LC()==1 and all(q.is_integer for q in g.all_coeffs())
print("g monic, max coeff bits",max(int(abs(q)).bit_length() for q in g.all_coeffs()))
D=sp.discriminant(g.as_expr(),Y)
out={"g":[int(q) for q in g.all_coeffs()],"c":int(c)}
for p in (59,73):
    print("p",p,"disc mod p",D%p)
    fl=sp.factor_list(g.as_expr(),Y,modulus=p)[1]
    facs=[[int(q)%p for q in sp.Poly(h,Y,modulus=p).all_coeffs()] for h,m in fl for _ in range(m)]
    print("  factor degrees",[len(h)-1 for h in facs]); out[str(p)]=facs
json.dump(out,open('modp.json','w'),indent=1)
