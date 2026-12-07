# Independent exact check of the claim mu <= 0.1477 (referee 1's t5): f = sum_{k<=2} b_k psi_{4k}, b_k as printed by t5.
import sympy as sp
from sympy import Rational as Q
u, v = sp.symbols('u v', real=True)
b = [Q(14097006025543, 13947554300000), Q(-999961, 968362550), Q(825, 821915014)]
H = [sp.hermite(4*k, u) for k in range(3)]           # physicists' Hermite, sympy's own implementation
P = sp.expand(sum(bk*h for bk, h in zip(b, H)))
Pp = sp.Poly(P, u)
assert all(m[0] % 2 == 0 for m in Pp.monoms())
Pv = sp.Poly(sum(c*v**(m[0]//2) for m, c in zip(Pp.monoms(), Pp.coeffs())), v)
print("deg in v:", Pv.degree(), " leading coeff > 0:", Pv.LC() > 0, " P(0) =", Pv.eval(0), float(Pv.eval(0)))
# exact real-root count on [0, oo) by sympy (isolating intervals, exact)
roots = sp.real_roots(Pv)
print("number of real roots of P(v) (with mult):", len(roots), "; those >= 0:", [r for r in roots if r >= 0])
print("count_roots on [0,oo):", Pv.count_roots(0, sp.oo))
# also check: H_{4k}(0) = (4k)!/(2k)!
H0 = [h.subs(u, 0) for h in H]
assert H0 == [sp.factorial(4*k)/sp.factorial(2*k) for k in range(3)]
rho = sum(b[k]*(8*k+1)*H0[k] for k in range(3))/sum(b[k]*H0[k] for k in range(3))
print("rho =", rho, float(rho))
# rigorous comparisons with rational bounds for pi: 3.14159265 < pi
pilo = Q(314159265, 10**8)
print("rho/(2 pi) <= rho/(2 pilo) =", float(rho/(2*pilo)), "  < 0.1477 :", rho/(2*pilo) < Q(1477, 10000), "  < 0.147672:", rho/(2*pilo) < Q(147672, 10**6))
print("rho^2 =", float(rho**2), " < 0.8609039:", rho**2 < Q(8609039, 10**7), " ; < 0.8609 ?", rho**2 < Q(8609, 10**4))
# sanity (independent numerical): check f = fhat and A(f)/f(0) by quadrature
import mpmath as mp
mp.mp.dps = 30
f = lambda x: sum(float(bk)*mp.hermite(4*k, mp.sqrt(2*mp.pi)*x) for k, bk in enumerate(b))*mp.exp(-mp.pi*x*x)
A = 2*mp.quad(lambda x: x*x*f(x), mp.linspace(0, 8, 33)); F0 = f(0)
print("numerical A(f)/f(0) =", A/F0, "  rho/(2pi) =", mp.mpf(sp.N(rho, 30))/(2*mp.pi))
for y in [0.3, 1.1, 2.0]:
    fh = 2*mp.quad(lambda x: f(x)*mp.cos(2*mp.pi*x*y), mp.linspace(0, 8, 65)); print("  fhat-f at", y, ":", mp.nstr(fh - f(y), 5))
print("min of f on grid [0,6]:", min(f(mp.mpf(i)/200) for i in range(1201)))
