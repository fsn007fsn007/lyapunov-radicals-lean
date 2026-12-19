import sympy as sp, pickle, json
x,y,lam=sp.symbols('x y lam')
e1,e2,e3=pickle.load(open('eqs.pkl','rb'))
rd=lambda f: sp.sympify(open(f).read().replace('^','**').strip().rstrip(';'),locals={'x':x,'y':y,'lam':lam})
g=rd('elim.txt'); c=[rd(f'cof{i}.txt') for i in (1,2,3)]
# clear denominators: D*g = sum (D*c_i) e_i with integer polys
D=sp.ilcm(*[sp.fraction(sp.Rational(t.as_coeff_Mul()[0]))[1] for ci in c+[g] for t in sp.Add.make_args(sp.expand(ci))])
L=lambda p: str(sp.expand(p)).replace('**','^')
f9=sp.sympify(open('../cert/f9.txt').read())
cg=sp.Poly(sp.expand(D*g),lam)
lean=f"""import Mathlib

/-! Elimination certificate (Singular `lift`), instance A = !![-5,2,1;0,-4,1;0,0,-3].
 e1,e2: Lagrange conditions (z = 1 chart), e3: value equation. Then g(lam) = 0. -/
theorem G225.elim_cert (x y lam : ℝ)
    (h1 : {L(e1)} = 0)
    (h2 : {L(e2)} = 0)
    (h3 : {L(e3)} = 0) :
    {L(D*g)} = 0 := by
  linear_combination ({L(D*c[0])}) * h1 + ({L(D*c[1])}) * h2 + ({L(D*c[2])}) * h3
"""
open('../pod/Cert.lean','w',encoding='utf-8').write(lean)
coeffs=[int(q) for q in reversed(sp.Poly(f9,lam).all_coeffs())]
open('../pod/IrredQ.lean','w',encoding='utf-8').write("import Mathlib\nopen Polynomial\n"
 "-- f9 over Z (coefficients low->high via ofCoeffList is internal); state as explicit polynomial\n"
 f"example : Irreducible ({' + '.join(f'C ({a}) * X ^ {i}' for i,a in enumerate(coeffs))} : ℤ[X]) := by\n  polynomial_irred\n")
print("D bits",int(D).bit_length(),"lean bytes",len(lean))
