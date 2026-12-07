# Second independent certifier (fast).  g(x) = x^2 - lam - e^{-pi x^2} R(x) - sum 2 w_j cos(2 pi xi_j x) > 0 on R.
# Closed form polynomial x Gaussian.  On each cell [c-r, c+r] (c dyadic): exact Taylor shift of R, order-n Taylor polynomial of g at c,
# Lagrange remainder obtained by INTERVAL EVALUATION of g^(n)/n! over the cell (Leibniz with enclosures of R^(j)/j! and of the
# Gaussian's Taylor coefficients on the cell) -- no Cramer inequality, no Hermite recurrence, no a-priori derivative bound.
# Then positivity of (Taylor polynomial - REM) on [-r, r] by bisection with quadratic lower bounds.  Tail by monotonicity.
import sys, json, time
from fractions import Fraction as Fr
from math import factorial
from flint import arb, arb_poly, arb_series, fmpq, ctx
PREC = 1024; ctx.prec = PREC
def q2arb(fr): return arb(fmpq(fr.numerator, fr.denominator))
def load(fn):
    d = json.load(open(fn))
    N = d['N']; dd = [Fr(s) for s in d['d']]; xi = [Fr(s) for s in d['nodes']]; w = [Fr(s) for s in d['weights']]; lam = Fr(d['lam'])
    if not (isinstance(N, int) and len(dd) == N+1 and len(xi) == len(w)): raise SystemExit('REJECT: malformed certificate')
    if not all(v >= 0 for v in w): raise SystemExit('REJECT: negative weight')
    return N, dd, xi, w, lam
def build_R(N, dd):
    deg = 4*N+2; pi = arb.pi(); co = [arb(0)]*(deg+1)
    for k, dk in enumerate(dd):
        n = 4*k+2; norm = (arb(2)**n*arb(factorial(n))*pi.sqrt()).sqrt()
        for j in range(n//2+1):
            m = n-2*j
            co[m] = co[m] + q2arb(Fr((-1)**j*factorial(n), factorial(j)*factorial(m))*dk)*(8*pi)**(m//2)/norm
    return co
def main():
    fn = sys.argv[1]; n = int(sys.argv[2]) if len(sys.argv) > 2 else 16; k0 = int(sys.argv[3]) if len(sys.argv) > 3 else 6; X = 8
    N, dd, xi, w, lam = load(fn); ctx.cap = n+1
    pi = arb.pi(); co = build_R(N, dd); R = arb_poly(co); deg = 4*N+2
    lamA = q2arb(lam); xiA = [2*pi*q2arb(v) for v in xi]; wA = [2*q2arb(v) for v in w]
    XA = arb(X); assert 2*pi*XA*XA > deg
    T = sum((abs(c)*XA**m for m, c in enumerate(co)), arb(0))*(-pi*XA*XA).exp()
    tail = XA*XA - lamA - T - sum(wA, arb(0))
    if not (tail > 0): raise SystemExit('REJECT: tail')
    cosrem = sum((wj*xj**n for wj, xj in zip(wA, xiA)), arb(0))/arb(factorial(n))     # sup |d^n/dx^n 2w cos|/n!
    r = arb(fmpq(1, 2**(k0+1))); tb = arb(0, r.upper())
    def horner(cf, t):
        v = arb(0)
        for a in reversed(cf): v = v*t + a
        return v
    ncell = nsub = 0; minlow = None; maxrem = arb(0); t0 = time.time()
    for num in range(X*2**k0):
        c = arb(fmpq(2*num+1, 2**(k0+1))); ncell += 1
        S = R(arb_poly([c, arb(1)]))                                   # exact shift: R(c+t)
        Sc = S.coeffs()[:n+1]
        Eser = (arb_series([c, 1])*arb_series([c, 1])*(-pi)).exp().coeffs()      # Gaussian Taylor coefficients at c, orders 0..n
        Eser = Eser + [arb(0)]*(n+1-len(Eser)); assert len(Eser) == n+1 and len(Sc) == n+1
        a = [sum((Sc[j]*Eser[i-j] for j in range(i+1)), arb(0)) for i in range(n)]    # K_h Taylor coeffs at c, orders < n
        # Taylor coeffs of g at c
        g = [-v for v in a]
        g[0] = g[0] + c*c - lamA; g[1] = g[1] + 2*c; g[2] = g[2] + 1
        cser = [arb(0)]*n
        for wj, xj in zip(wA, xiA):
            cs = (arb_series([c, 1])*xj).cos().coeffs(); cs = cs + [arb(0)]*(n+1-len(cs))
            for i in range(n): g[i] = g[i] - wj*cs[i]
        # remainder: enclosure of K_h^(n)/n! over the cell
        Sb = S(arb_poly([tb, arb(1)])).coeffs()[:n+1]                   # R^(j)(x)/j!, x in cell
        xb = c + tb
        Eb = (arb_series([xb, 1])*arb_series([xb, 1])*(-pi)).exp().coeffs(); Eb = Eb + [arb(0)]*(n+1-len(Eb))
        assert len(Sb) == n+1 and len(Eb) == n+1
        top = sum((Sb[j]*Eb[n-j] for j in range(n+1)), arb(0))
        REM = (abs(top) + cosrem)*r**n; REMu = REM.upper()
        assert REMu.is_finite()
        if REMu > maxrem: maxrem = REMu
        g1 = [i*g[i] for i in range(1, n)]; g2 = [i*g1[i] for i in range(1, n-1)]
        stack = [(Fr(-1, 2**(k0+1)), Fr(1, 2**(k0+1)))]
        while stack:
            lo, hi = stack.pop(); cm = q2arb((lo+hi)/2); rho = q2arb((hi-lo)/2)
            Tm = horner(g, cm) - REMu; T1 = horner(g1, cm); T2 = horner(g2, cm + arb(0, rho.upper())); l2 = T2.lower()
            if l2 > 0:
                b1 = Tm - T1*T1/(2*l2); b2 = Tm - abs(T1)*rho; ok = (b1 > 0) or (b2 > 0); b = b1 if b1 > 0 else b2
            else:
                b = Tm - abs(T1)*rho + l2*rho*rho/2; ok = b > 0
            if ok:
                nsub += 1; bl = b.lower()
                if minlow is None or bl < minlow[0]: minlow = (bl, float(c.mid()) + float((lo+hi)/2))
            else:
                if Tm < 0: raise SystemExit('REJECT: g < 0 PROVED at x ~ %.15f : g in %s' % (float(c.mid()) + float((lo+hi)/2), (Tm + REMu*arb(0, 1)).str(10) if False else Tm.str(10)))
                if hi - lo < Fr(1, 2**80): raise SystemExit('REJECT: cannot certify near x ~ %.15f : T-REM = %s' % (float(c.mid()) + float((lo+hi)/2), Tm.str(10)))
                m = (lo+hi)/2; stack.append((lo, m)); stack.append((m, hi))
    print('%s: N=%d atoms=%d  order n=%d  cell radius 2^-%d  cells %d  sub-intervals %d  max REM %s  %.1fs' % (fn, N, len(xi), n, k0+1, ncell, nsub, maxrem.str(4), time.time()-t0))
    print('  tail: g >= %s for |x| >= %d' % (tail.lower().str(8), X))
    print('  CERTIFIED g > 0 on R; smallest certified lower bound %s near x ~ %.10f' % (minlow[0].str(8), minlow[1]))
    print('  lam = %s  =>  Lambda >= 4 pi^2 lam^2 >= %s' % (str(lam), (4*pi*pi*lamA*lamA).lower().str(22)))
main()
