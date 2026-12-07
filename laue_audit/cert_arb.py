# Independent certifier: g(x) = x^2 - lam - e^{-pi x^2} R(x) - sum 2 w_j cos(2 pi xi_j x) > 0 on all of R.
# Method: closed form polynomial x Gaussian, exact Taylor SHIFT of R to each cell centre (no truncation: R is a polynomial),
# interval enclosure of g'' on the cell, quadratic lower bound; tail by monotonicity of x^m e^{-pi x^2}.  No Cramer bound, no Taylor remainder.
import sys, json, time
from fractions import Fraction as Fr
from math import factorial
from flint import arb, arb_poly, fmpq, ctx
ctx.prec = int(sys.argv[3]) if len(sys.argv) > 3 else 1500
def q2arb(fr): return arb(fmpq(fr.numerator, fr.denominator))
def load(fn):
    d = json.load(open(fn))
    assert set(d.keys()) >= {'N', 'd', 'nodes', 'weights', 'lam'}
    N = d['N']; dd = [Fr(s) for s in d['d']]; xi = [Fr(s) for s in d['nodes']]; w = [Fr(s) for s in d['weights']]; lam = Fr(d['lam'])
    assert len(dd) == N+1 and len(xi) == len(w)
    assert all(v >= 0 for v in w), 'negative weight'
    return N, dd, xi, w, lam
def build_R(N, dd):
    # R(x) = sum_k d_k H_n(sqrt(2pi) x)/sqrt(2^n n! sqrt(pi)), n = 4k+2 ; H_n(u) = sum_j (-1)^j n!/(j!(n-2j)!) (2u)^(n-2j)
    deg = 4*N+2; pi = arb.pi(); co = [arb(0)]*(deg+1)
    acc = [Fr(0)]*(deg+1)   # exact rational part per (k) can't be merged (norms irrational) -> ball sums
    for k, dk in enumerate(dd):
        n = 4*k+2
        norm = (arb(2)**n*arb(factorial(n))*pi.sqrt()).sqrt()
        for j in range(n//2+1):
            m = n-2*j
            c = Fr((-1)**j*factorial(n), factorial(j)*factorial(m))*dk     # coefficient of (2u)^m ; (2u)^m = (8 pi)^(m/2) x^m
            co[m] = co[m] + q2arb(c)*(8*pi)**(m//2)/norm
    return co
def main():
    fn = sys.argv[1]; X = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    N, dd, xi, w, lam = load(fn)
    pi = arb.pi(); co = build_R(N, dd); R = arb_poly(co); deg = 4*N+2
    lamA = q2arb(lam); xiA = [2*pi*q2arb(v) for v in xi]; wA = [2*q2arb(v) for v in w]   # 2 w_j cos(xiA_j x)
    # ---- tail: for x >= X >= sqrt(deg/(2 pi)) every x^m e^{-pi x^2} is decreasing
    XA = arb(X); assert 2*pi*XA*XA > deg
    T = sum((abs(c)*XA**m for m, c in enumerate(co)), arb(0))*(-pi*XA*XA).exp()
    tail = XA*XA - lamA - T - sum(wA, arb(0))
    assert tail > 0, 'tail fails'
    print('tail: for |x|>=%d  g >= %s   (T=%s)' % (X, tail.str(8), T.str(5)))
    # ---- cells
    def cell(num, k):   # [num/2^k, (num+1)/2^k]
        c = arb(fmpq(2*num+1, 2**(k+1))); r = arb(fmpq(1, 2**(k+1)))
        S = R(arb_poly([c, arb(1)])); S1 = S.derivative(); S2 = S1.derivative()
        t = arb(0, r.upper()); xI = c + t
        # centre values
        Ec = (-pi*c*c).exp(); R0, R1 = S[0], S[1]
        A = c*c - lamA - Ec*R0 - sum((wj*(xj*c).cos() for wj, xj in zip(wA, xiA)), arb(0))
        B = 2*c - Ec*(R1 - 2*pi*c*R0) + sum((wj*xj*(xj*c).sin() for wj, xj in zip(wA, xiA)), arb(0))
        # g'' on the cell
        EI = (-pi*xI*xI).exp(); r0, r1, r2 = S(t), S1(t), S2(t)
        G2 = 2 - EI*(r2 - 4*pi*xI*r1 + (4*pi*pi*xI*xI - 2*pi)*r0) + sum((wj*xj*xj*(xj*xI).cos() for wj, xj in zip(wA, xiA)), arb(0))
        lo = G2.lower()
        if lo > 0:
            b1 = A - B*B/(2*lo); b2 = A - abs(B)*r
            b = b1 if (b1.lower() > b2.lower()) else b2
        else:
            b = A - abs(B)*r + lo*r*r/2
        return b, A
    k0 = 6; stack = [(i, k0) for i in range(X*2**k0)]
    ncell = 0; maxk = k0; minb = None; minA = None; t0 = time.time(); KMAX = 70
    while stack:
        num, k = stack.pop()
        b, A = cell(num, k); ncell += 1
        if b > 0:
            bl = b.lower()
            if minb is None or bl < minb[0]: minb = (bl, num, k)
            if minA is None or A.lower() < minA[0]: minA = (A.lower(), num, k)
            maxk = max(maxk, k)
        else:
            if A.upper() < 0 or (A < 0):
                print('REJECT: g < 0 certified at x = %d/2^%d ~ %.15g : g = %s' % (2*num+1, k+1, (2*num+1)/2**(k+1), A.str(10))); return 1
            if k >= KMAX:
                print('FAIL: depth limit at x ~ %.17g  g(c) = %s' % ((2*num+1)/2**(k+1), A.str(10))); return 1
            stack.append((2*num, k+1)); stack.append((2*num+1, k+1))
    print('CERTIFIED g > 0 on [0,%d] (and by evenness + tail on R): cells %d, max depth 2^-%d, time %.0fs' % (X, ncell, maxk, time.time()-t0))
    print('  smallest certified cell lower bound: %s on cell at x ~ %.12f (width 2^-%d)' % (minb[0].str(8), (2*minb[1]+1)/2**(minb[2]+1), minb[2]))
    print('  smallest centre value seen: %s at x ~ %.12f' % (minA[0].str(8), (2*minA[1]+1)/2**(minA[2]+1)))
    l2 = 4*pi*pi*lamA*lamA
    print('  lam = %s   =>  Lambda >= 4 pi^2 lam^2 = %s' % (str(lam.numerator/ lam.denominator), l2.str(22)))
    return 0
sys.exit(main())
