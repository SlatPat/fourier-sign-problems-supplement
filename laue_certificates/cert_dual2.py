"""RIGOROUS verification of a dual certificate (Taylor-model version; replaces cert_dual.py, which suffers from interval
wrapping in the Hermite recurrence for N >= 24).

Certificate (JSON; decimal strings = exact rationals): N, d[0..N], nodes xi_j > 0, weights om_j >= 0, lam.
Verified:   g(x) := x^2 - lam - sum_k d_k phi_{4k+2}(s x) - sum_j 2 om_j cos(2 pi xi_j x) > 0  for all real x,   s = sqrt(2 pi),
            phi_n = orthonormal Hermite function.
Consequence (notes_laue.txt, Thm 3.1): mu >= lam and Laue's constant >= 4 pi^2 lam^2.

Method (Arb balls via python-flint).  [0, XT] is cut into intervals [m-r, m+r] with RATIONAL endpoints.  On each:
  (1) the Taylor polynomial T(t) = sum_{i<K} a_i t^i of g at the point m is computed with arb_series (ball coefficients, the
      expansion point is an exact rational, so there is no interval wrapping);
  (2) Lagrange remainder: |g(m+t) - T(t)| <= REM := r^K/K! * sup|g^(K)|, with the global bound (K >= 3)
        sup|g^(K)| <= s^K C sum_k |d_k| prod_{i=1..K} sqrt(2(4k+2+i)) + sum_j 2 om_j (2 pi xi_j)^K ,   C = 1.09 pi^(-1/4),
      from phi_n' = sqrt(n/2) phi_{n-1} - sqrt((n+1)/2) phi_{n+1} and Cramer's inequality |phi_n| <= 1.086435 pi^(-1/4);
  (3) T(t) - REM > 0 on [-r, r] is proved by bisection in t with the enclosures
        T >= T(c) - |T'(c)| rho + min(0, inf T''(J)) rho^2/2,   or  T >= T(c) - T'(c)^2/(2 inf T''(J)) if inf T''(J) > 0,
      on J = [c-rho, c+rho] (Horner in ball arithmetic for the degree-(K-1) polynomial T).
For x >= XT: g(x) >= x^2 - lam - C sum|d_k| - 2 sum om_j > 0.
usage: cert_dual2.py cert.json [prec_bits=256] [K=20] [r=1/64]"""
import sys as _sys
if not __debug__:
    _sys.exit('Refusing to run with python -O: the checks in this verifier are assert statements.')
import sys, json, time
from fractions import Fraction as Fr
from flint import arb, arb_series, fmpq, ctx
def Q(v):
    f = Fr(v); return arb(fmpq(f.numerator, f.denominator))
def main(path, prec=256, K=20, rr=Fr(1, 64)):
    ctx.prec = prec; ctx.cap = K
    c = json.load(open(path))
    N = c['N']; d = [Q(s) for s in c['d']]; xi = [Q(s) for s in c['nodes']]; om = [Q(s) for s in c['weights']]; lam = Q(c['lam'])
    assert lam >= 0, 'lam must be nonnegative for the bound 4 pi^2 lam^2'
    assert len(d) == N+1 and len(xi) == len(om) and K >= 3
    assert all(Fr(s) >= 0 for s in c['weights']) and all(Fr(s) > 0 for s in c['nodes'])
    pi = arb.pi(); s = (2*pi).sqrt(); nmax = 4*N+2
    ca = [(arb(2)/(n+1)).sqrt() for n in range(nmax+1)]; cb = [(arb(n)/(n+1)).sqrt() for n in range(nmax+1)]
    pim4 = pi**(-arb(1)/4); C = arb('1.09')*pim4
    # global bound for the K-th derivative
    GK = arb(0)
    for k in range(N+1):
        pr = arb(1)
        for i in range(1, K+1): pr *= arb(2*(4*k+2+i)).sqrt()
        GK += abs(d[k])*pr
    GK = s**K*C*GK + sum(2*w*(2*pi*a)**K for a, w in zip(xi, om))
    fac = arb(1)
    for i in range(2, K+1): fac *= i
    rb = Q(rr); REM = rb**K/fac*GK
    def taylor(m):
        """ball Taylor coefficients a_0..a_{K-1} of g at the rational point m"""
        x = arb_series([Q(m), 1]); u = x*s
        p0 = (u*u*(-arb(1)/2)).exp()*pim4; p1 = u*p0*arb(2).sqrt()
        h = arb_series([0]); prev, cur = p0, p1
        for n in range(1, nmax+1):
            if n % 4 == 2: h = h + cur*d[(n-2)//4]
            prev, cur = cur, u*cur*ca[n] - prev*cb[n]
        g = x*x - lam - h
        for a, w in zip(xi, om): g = g - (x*(2*pi*a)).cos()*(2*w)
        co = g.coeffs(); co = co + [arb(0)]*(K-len(co))
        return co[:K]
    def horner(co, t):
        v = arb(0)
        for a in reversed(co): v = v*t + a
        return v
    H = C*sum(abs(v) for v in d); W = 2*sum(om)
    XT = Fr(int(float((lam + H + W).sqrt().upper())*64)+2, 64)
    assert Q(XT)*Q(XT) - lam - H - W > 0
    t0 = time.time(); nbig = 0; nsub = 0; minlow = None; a = Fr(0)
    while a < XT:
        m = a + rr; nbig += 1
        co = taylor(m)
        assert all(v.is_finite() for v in co)
        co1 = [i*co[i] for i in range(1, K)]; co2 = [i*co1[i] for i in range(1, K-1)]
        stack = [(-rr, rr)]
        while stack:
            lo, hi = stack.pop(); cm = (lo+hi)/2; rho = (hi-lo)/2
            cb_ = Q(cm); rhob = Q(rho)
            Tm = horner(co, cb_) - REM; T1 = horner(co1, cb_); T2 = horner(co2, cb_ + rhob*arb(0, 1))
            ok = False; lo2 = T2.lower()
            if lo2 > 0:
                l1 = Tm - T1*T1/(2*lo2); l2 = Tm - abs(T1)*rhob
                if l1 > 0 or l2 > 0: ok = True; lv = max(float(l1.lower()), float(l2.lower()))
            elif lo2 <= 0:
                l1 = Tm - abs(T1)*rhob + lo2*rhob*rhob/2
                if l1 > 0: ok = True; lv = float(l1.lower())
            if ok:
                nsub += 1; minlow = lv if minlow is None else min(minlow, lv)
            else:
                if rho < Fr(1, 2**70): raise SystemExit('FAILED near x = %.15f (T(c)-REM in %s)' % (float(m+cm), Tm.str(10)))
                stack.append((lo, cm)); stack.append((cm, hi))
        a = a + 2*rr
    L = 4*pi*pi*lam*lam
    print('certificate', path)
    print('N=%d, %d nodes, prec=%d bits, Taylor order K=%d, r=%s, remainder bound REM <= %s' % (N, len(xi), prec, K, rr, REM.upper().str(5)))
    print('XT=%s; %d Taylor intervals, %d sub-intervals; min certified lower bound of g: %.3e; %.1fs' % (XT, nbig, nsub, minlow, time.time()-t0))
    print('CERTIFIED: g > 0 on R.   lam = %s' % c['lam'])
    print('CERTIFIED: Laue constant >= 4 pi^2 lam^2 >= %s' % L.lower().str(18))
if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 256, int(sys.argv[3]) if len(sys.argv) > 3 else 20, Fr(sys.argv[4]) if len(sys.argv) > 4 else Fr(1, 64))
