# Independent exact audit of the primal certificate f(x) = e^{-pi x^2} sum_k b_k H_{4k}(sqrt(2 pi) x), b_k rational.
#  * f^ = f automatically (H_{4k}(sqrt(2pi)x)e^{-pi x^2} has eigenvalue (-i)^{4k}=1) -- checked numerically below for the actual data
#  * f >= 0  <=>  q(s) = sum_k b_k H_{4k}(sqrt(s)) >= 0 for s = 2 pi x^2 >= 0 ; q in Q[s] ; exact Sturm count on (0, inf) + q(0) > 0
#  * f(0) = sum b_k (4k)!/(2k)! ;  int x^2 f = (1/2pi) sum b_k (8k+1)(4k)!/(2k)!  ;  Lambda <= (ratio)^2  (rational)
import sys, json, time
from fractions import Fraction as Fr
from math import factorial
from flint import fmpq, fmpq_poly, fmpz
def Q(fr): return fmpq(fr.numerator, fr.denominator)
def load(fn):
    d = json.load(open(fn)); b = [Fr(s) for s in d['b']]; assert len(b) == d['N']+1
    return d['N'], b
def qpoly(b):
    N = len(b)-1; co = [Fr(0)]*(2*N+1)
    for k, bk in enumerate(b):
        n = 4*k
        for j in range(n//2+1):
            m = n-2*j           # (2u)^m = 2^m s^(m/2)
            co[m//2] += bk*Fr((-1)**j*factorial(n), factorial(j)*factorial(m))*2**m
    return co
def sturm_count_pos(co):
    """number of distinct real roots of q in (0, +inf), exact, via Sturm chain over Q (fmpq_poly)"""
    p0 = fmpq_poly([Q(c) for c in co]); p1 = p0.derivative()
    chain = [p0, p1]
    while chain[-1].degree() > 0:
        a, b = chain[-2], chain[-1]
        r = a - (a // b)*b
        if r.degree() < 0 or r == 0: break
        chain.append(-r)
    gcd_deg = chain[-1].degree() if (chain[-2] - (chain[-2]//chain[-1])*chain[-1]) == 0 else 0
    def sgn(v): return (v > 0) - (v < 0)
    def var(seq):
        s = [x for x in seq if x != 0]; return sum(1 for i in range(len(s)-1) if s[i] != s[i+1])
    at0 = [sgn(p.coeffs()[0]) if p.degree() >= 0 else 0 for p in chain]       # value at 0
    atinf = [sgn(p.coeffs()[-1]) for p in chain]                               # sign at +inf = leading coeff
    return var(at0) - var(atinf), len(chain), chain[-1].degree()
def main():
    fn = sys.argv[1]; N, b = load(fn)
    co = qpoly(b)
    t0 = time.time()
    f0 = sum(bk*Fr(factorial(4*k), factorial(2*k)) for k, bk in enumerate(b))
    m2 = sum(bk*(8*k+1)*Fr(factorial(4*k), factorial(2*k)) for k, bk in enumerate(b))
    assert co[0] == f0
    ratio = m2/f0
    import mpmath as mp; mp.mp.dps = 60
    rr = mp.mpf(ratio.numerator)/ratio.denominator
    print(fn, 'N', N); print(' f(0) =', mp.nstr(mp.mpf(f0.numerator)/f0.denominator, 40), ' q(0)>0:', co[0] > 0, ' lead>0:', co[-1] > 0)
    print(' 2 pi mu_up = ratio =', mp.nstr(rr, 40)); print(' mu_up =', mp.nstr(rr/(2*mp.pi), 40)); print(' Lambda_up = ratio^2 =', mp.nstr(rr*rr, 40))
    nroots, L, lastdeg = sturm_count_pos(co)
    print(' Sturm: chain length %d, last degree %d (0 => squarefree), #distinct real roots in (0,inf) = %d   [%.0fs]' % (L, lastdeg, nroots, time.time()-t0))
    ok = (nroots == 0 and co[0] > 0 and lastdeg == 0)
    print(' f > 0 on R:', ok)
    # numeric cross-checks (not part of proof): f^ = f at a few points by quadrature, int x^2 f by quadrature, min of f
    def f(x):
        u = mp.sqrt(2*mp.pi)*x
        return mp.exp(-mp.pi*x*x)*sum((mp.mpf(bk.numerator)/bk.denominator)*mp.hermite(4*k, u) for k, bk in enumerate(b))
    if N <= 32:
        mp.mp.dps = 40
        pts = [mp.mpf(i)/4 for i in range(0, 41)]
        for y in (mp.mpf('0.3'), mp.mpf('1.27'), mp.mpf('2.5')):
            fh = mp.quad(lambda x: 2*f(x)*mp.cos(2*mp.pi*x*y), pts)
            print('   y=%s  fhat-f = %s' % (y, mp.nstr(fh - f(y), 5)))
        A = mp.quad(lambda x: 2*x*x*f(x), pts); print('   quad int x^2 f - exact =', mp.nstr(A - m2.numerator/mp.mpf(m2.denominator)/(2*mp.pi), 5))
    return 0 if ok else 1
sys.exit(main())
