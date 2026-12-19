import sympy as sp, pickle
x,y,lam=sp.symbols('x y lam')
e1,e2,e3=pickle.load(open('eqs.pkl','rb'))
rd=lambda f: sp.sympify(open(f).read().replace('^','**').strip().rstrip(';'),locals={'x':x,'y':y,'lam':lam})
g=rd('elim.txt'); c=[rd(f'cof{i}.txt') for i in (1,2,3)]
print("identity holds:",sp.expand(c[0]*e1+c[1]*e2+c[2]*e3-g)==0)
print("factor elim:",[(sp.degree(f,lam),m) for f,m in sp.factor_list(g,lam)[1]])
f9=sp.sympify(open('f9.txt').read()); print("f9 divides elim:",sp.rem(sp.Poly(g,lam),sp.Poly(f9,lam)).is_zero)
q=sp.quo(sp.Poly(g,lam),sp.Poly(f9,lam)); print("cofactor:",q)
dens=[sp.lcm([sp.fraction(sp.Rational(t.as_coeff_Mul()[0]))[1] for t in sp.Add.make_args(sp.expand(ci))]) for ci in c]
print("denominators lcm bits",[int(d).bit_length() for d in dens]); print("terms",[len(sp.Add.make_args(sp.expand(ci))) for ci in c])
mb=max(int(abs(sp.fraction(sp.Rational(t.as_coeff_Mul()[0]))[0])).bit_length() for ci in c for t in sp.Add.make_args(sp.expand(ci)))
print("max numerator bits",mb)
