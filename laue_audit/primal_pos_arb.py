# Second, non-Sturm, rigorous proof that q(s) = sum_k b_k H_{4k}(sqrt s) > 0 on [0, inf)   (=> f > 0 on R).
#  * s >= S: Fujiwara root bound (exact rationals -> safely rounded up) + positive leading coefficient
#  * [0, S]: cells [c-r, c+r], ball Taylor shift (the shift of a polynomial is exact; balls only carry rounding), then
#            bisection in t with quadratic lower bounds.  All decisions in Arb ball arithmetic.
import sys, json, time
from fractions import Fraction as Fr
from math import factorial
from flint import arb, arb_poly, fmpq, ctx
ctx.prec = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
def q2arb(fr): return arb(fmpq(fr.numerator, fr.denominator))
P = json.load(open(sys.argv[1])); b = [Fr(s) for s in P['b']]; N = P['N']; assert len(b) == N+1
co = [Fr(0)]*(2*N+1)
for k, bk in enumerate(b):
    n = 4*k
    for j in range(n//2+1):
        m = n-2*j; co[m//2] += bk*Fr((-1)**j*factorial(n), factorial(j)*factorial(m))*2**m
deg = 2*N; assert co[deg] > 0 and co[0] > 0
# Fujiwara: every root z has |z| <= 2 max_i |a_{deg-i}/a_deg|^(1/i)
S = 0
for i in range(1, deg+1):
    ratio = abs(co[deg-i]/co[deg])
    if ratio == 0: continue
    # smallest integer B with B^i >= ratio, by integer search
    B = 1
    while Fr(B)**i < ratio: B *= 2
    lo_, hi_ = B//2, B
    while hi_ - lo_ > 1:
        mid = (lo_+hi_)//2
        if Fr(mid)**i >= ratio: hi_ = mid
        else: lo_ = mid
    S = max(S, hi_)
S = 2*S
print('degree %d; Fujiwara root bound S = %d  (no roots with |z| > S; leading coeff > 0 => q > 0 on (S, inf))' % (deg, S))
Qp = arb_poly([q2arb(c) for c in co])
def horner(cf, t):
    v = arb(0)
    for a in reversed(cf): v = v*t + a
    return v
k0 = 2; rr = Fr(1, 2**(k0+1)); t0 = time.time(); nsub = 0; maxdepth = 0; minrel = None
for num in range(S*2**k0):
    c = Fr(2*num+1, 2**(k0+1))
    Sh = Qp(arb_poly([q2arb(c), arb(1)])).coeffs()
    scale = abs(Sh[0]) + abs(Sh[2])     # for reporting only
    g1 = [i*Sh[i] for i in range(1, len(Sh))]; g2 = [i*g1[i] for i in range(1, len(g1))]
    stack = [(-rr, rr, 0)]
    while stack:
        lo, hi, dpt = stack.pop(); cm = q2arb((lo+hi)/2); rho = q2arb((hi-lo)/2)
        Tm = horner(Sh, cm); T1 = horner(g1, cm); T2 = horner(g2, cm + arb(0, rho.upper())); l2 = T2.lower()
        if l2 > 0:
            b1 = Tm - T1*T1/(2*l2); b2 = Tm - abs(T1)*rho; ok = (b1 > 0) or (b2 > 0)
        else:
            ok = (Tm - abs(T1)*rho + l2*rho*rho/2) > 0
        if ok:
            nsub += 1; maxdepth = max(maxdepth, dpt)
        else:
            if Tm < 0: raise SystemExit('REJECT: q < 0 PROVED at s = %.20f (x = %.12f)' % (float(c+(lo+hi)/2), (float(c+(lo+hi)/2)/6.283185307179586)**0.5))
            if dpt > 600: raise SystemExit('REJECT: cannot certify near s = %.20f' % float(c+(lo+hi)/2))
            m = (lo+hi)/2; stack.append((lo, m, dpt+1)); stack.append((m, hi, dpt+1))
print('CERTIFIED q > 0 on [0, %d]: %d cells, %d sub-intervals, max bisection depth %d, prec %d bits, %.0fs' % (S, S*2**k0, nsub, maxdepth, ctx.prec, time.time()-t0))
print('=> f > 0 on R')
