"""RIGOROUS upper bound for Laue's constant from an explicit Fourier-self-dual nonnegative function
     f(x) = e^{-pi x^2} sum_{k=0}^N b_k H_{4k}(sqrt(2 pi) x),      b_k in Q  (H_n physicists' Hermite polynomials).
Facts used (notes_laue.txt, section 1 and 5):  psi_n(x) = H_n(sqrt(2pi)x) e^{-pi x^2} satisfies  FT psi_n = (-i)^n psi_n,
  int x^2 psi_n dx = (-i)^n (2n+1) H_n(0)/(2 pi),  H_{4k}(0) = (4k)!/(2k)!.   Hence f = fhat and
     Var(p) Var(p~) = 4 pi^2 (int x^2 f / f(0))^2 = rho^2,   rho = sum b_k (8k+1) H_{4k}(0) / sum b_k H_{4k}(0)   (a rational number).
Checked here, exactly:  p(z) = sum_k b_k H_{4k}(sqrt z) in Q[z] has p(0) > 0 and no root in [0, infinity)  (so f > 0 on R);
  root isolation: Arb (fmpz_poly.complex_roots, certified isolation of ALL roots with multiplicity).
usage: cert_primal.py cert.json"""
import sys as _sys
if not __debug__:
    _sys.exit('Refusing to run with python -O: the checks in this verifier are assert statements.')
import sys, json
from fractions import Fraction as Fr
from math import factorial
import flint
from flint import fmpz_poly, fmpq
def herm_even_coeffs(n):
    """H_n(u) for even n as polynomial in z=u^2: H_n(u) = n! sum_{m=0}^{n/2} (-1)^m (2u)^{n-2m} / (m! (n-2m)!)"""
    out = [0]*(n//2+1)
    for m in range(n//2+1):
        out[(n-2*m)//2] = (-1)**m * factorial(n) * 2**(n-2*m) // (factorial(m)*factorial(n-2*m))
    return out
def main(path):
    c = json.load(open(path)); N = c['N']; b = [Fr(s) for s in c['b']]
    assert len(b) == N+1
    p = [Fr(0)]*(2*N+1)
    for k in range(N+1):
        for i, v in enumerate(herm_even_coeffs(4*k)): p[i] += b[k]*v
    H0 = [Fr(factorial(4*k), factorial(2*k)) for k in range(N+1)]
    assert all(herm_even_coeffs(4*k)[0] == H0[k] for k in range(N+1))
    F0 = sum(b[k]*H0[k] for k in range(N+1)); assert F0 == p[0] and F0 > 0
    rho = sum(b[k]*(8*k+1)*H0[k] for k in range(N+1))/F0
    assert p[-1] > 0, 'leading coefficient must be positive'
    # integer polynomial with the same roots
    den = 1
    for v in p: den = den*v.denominator//__import__('math').gcd(den, v.denominator)
    P = fmpz_poly([int(v*den) for v in p])
    deg = P.degree(); assert deg == 2*N
    for prec in (2000, 8000, 30000):
        flint.ctx.prec = prec
        roots = P.complex_roots()
        assert sum(m for _, m in roots) == deg
        bad = 0; nreal = 0; minim = None
        for r, m in roots:
            if r.imag == 0:
                nreal += 1
                if not (r.real < 0): bad += 1
            elif r.imag.contains(0): bad += 1
            else:
                a = abs(r.imag).lower(); minim = a if minim is None else min(minim, a)
        if bad == 0: break
    assert bad == 0, 'could not exclude a nonnegative real root'
    print('certificate', path)
    print('N=%d: degree of p in z: %d; all %d roots isolated; real roots: %d (all negative); min |Im| of non-real roots >= %s' % (N, deg, deg, nreal, str(minim)))
    print('p(0) = f(0) > 0, leading coefficient > 0, no root in [0,inf)  =>  f > 0 on R;  f = fhat by construction.')
    rho2 = rho*rho
    k = 18; upi = int(rho2*10**k)+1; s_up = '0.' + str(upi).zfill(k)
    assert Fr(upi, 10**k) > rho2 and upi < 10**k
    print('CERTIFIED: Laue constant <= rho^2 < %s   (rho^2 is an explicit rational; decimal rounded up)' % s_up)
    q = rho.numerator*10**20//rho.denominator   # exact truncation (rho > 0)
    print('rho = 2 pi * (int x^2 f / f(0)) = %d.%s... (exact rational, truncated to 20 digits)' % (q//10**20, str(q%10**20).zfill(20)))
    return rho2
if __name__ == "__main__":
    main(sys.argv[1])
