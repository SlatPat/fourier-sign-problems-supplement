"""Exact-rational helpers mirroring the Lean list functions in LaueConstant/Upper/PolyGauss.lean.
Polynomials are coefficient lists (constant term first) in the variable z = 2*pi*x^2;
the density is f(x) = q(2 pi x^2) e^{-pi x^2}."""
import json
from fractions import Fraction as Fr
from math import factorial
S = './'  # directory containing the source certificate files (see supplement/laue_certificates)
def herm_even(n):
    "physicists' H_n(u), n even, as a polynomial in z=u^2"
    out = [0]*(n//2+1)
    for m in range(n//2+1):
        out[(n-2*m)//2] = (-1)**m * factorial(n) * 2**(n-2*m) // (factorial(m)*factorial(n-2*m))
    return out
def load_K(K):
    "auditLaue/upper_cert_K*.json: Q = sum a_k (2k)!/(4k)! H_{4k}(x/sqrt2)?? -- see verify_upper.py: R(t)=Q(sqrt t), H_n explicit"
    d = json.load(open(S+'auditLaue/upper_cert_K%d.json' % K)); a = [Fr(n, m) for n, m in d['a']]
    assert sum(a) == 1
    R = [Fr(0)]*(2*K+1)
    for k in range(K+1):
        h = herm_even(4*k); f = Fr(factorial(2*k), factorial(4*k))
        for i in range(2*k+1): R[i] += a[k]*f*h[i]
    return R
def load_N(N):
    "laue/cert_primal_N*.json: p(z) = sum b_k H_{4k}(sqrt z), normalised here to p(0) = 1"
    c = json.load(open(S+'laue/cert_primal_N%d.json' % N)); b = [Fr(s) for s in c['b']]
    p = [Fr(0)]*(2*N+1)
    for k in range(N+1):
        for i, v in enumerate(herm_even(4*k)): p[i] += b[k]*v
    return [v/p[0] for v in p]
def add(p, q):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0)+(q[i] if i < len(q) else 0) for i in range(n)]
def smul(a, p): return [a*c for c in p]
def deriv(p): return [i*p[i] for i in range(1, len(p))]
def Sop(q): return add(smul(2, deriv(q)), smul(-1, q))
def Wop(q):
    s = Sop(q); return smul(-1, add(s, [Fr(0)]+Sop(s)))
def Top(p):
    acc = []
    for c in reversed(p): acc = add([c], Wop(acc))
    return acc
def mom(j, p):
    d = 1
    for i in range(1, j+1): d *= 2*i-1
    tot = Fr(0)
    for c in p:
        tot += c*d; d *= 2*j+1; j += 1
    return tot
def strip(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p
def shift(p, a):
    n = len(p); q = list(p)
    for i in range(n-1):
        for j in range(n-2, i-1, -1): q[j] += a*q[j+1]
    return q
def q2l(x):
    x = Fr(x); return "(%d / %d)" % (x.numerator, x.denominator) if x.denominator != 1 else ("%d" % x.numerator if x >= 0 else "(%d)" % x.numerator)
if __name__ == "__main__":
    for name, c in [('K2', load_K(2)), ('K4', load_K(4)), ('K8', load_K(8)), ('K12', load_K(12)), ('N32', load_N(32)), ('N64', load_N(64))]:
        t = Top(c)
        print(name, 'len', len(c), 'T c == c:', strip(t) == strip(c), len(t), 'mom0 =', mom(0, c), ' c0 =', c[0], ' mom1^2 = %.18f' % float(mom(1, c)**2))
