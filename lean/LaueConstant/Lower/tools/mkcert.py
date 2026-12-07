"""Convert a dual certificate (JSON, x-variable, orthonormal Hermite functions) into integer data for the Lean checker
(u-variable, u = sqrt(2 pi) x):   G(u) = u^2 - rho - (Z(u)/D) e^{-u^2/2} - sum_j (wn_j/Dw) cos((en_j/De) u),
Z = sum_k ns_k H_{4k+2} (physicists' Hermite).  Prints the largest admissible rho (numerically) and writes Lean data."""
import json, sys
from fractions import Fraction as Fr
from mpmath import mp, mpf, sqrt, pi, exp, cos, sin, factorial, nstr, floor, findroot
mp.dps = 220
path = sys.argv[1]; name = sys.argv[2]; out = sys.argv[3]
eD = int(sys.argv[4]) if len(sys.argv) > 4 else 200
c = json.load(open(path))
N = c['N']; d = [mpf(s) for s in c['d']]; xi = [mpf(s) for s in c['nodes']]; om = [mpf(s) for s in c['weights']]; lam = mpf(c['lam'])
s2p = sqrt(2*pi)
ck = [2*pi*d[k]/sqrt(mpf(2)**(4*k+2)*factorial(4*k+2)*sqrt(pi)) for k in range(N+1)]
eta = [s2p*a for a in xi]; w = [4*pi*o for o in om]
D = 2**eD; Dw = 2**40; De = 2**40
ns = [int(mp.nint(v*D)) for v in ck]
wn = [int(mp.nint(v*Dw)) for v in w]; en = [int(mp.nint(v*De)) for v in eta]
assert all(v >= 0 for v in wn)
# exact polynomial Z
def herm(n):
    H = [1]
    for i in range(n):
        new = [0]*(len(H)+1)
        for j, a in enumerate(H):
            new[j+1] += 2*a
            if j >= 1: new[j-1] -= j*a
        H = new
    return H
Z = [0]*(4*N+3)
for k in range(N+1):
    for j, a in enumerate(herm(4*k+2)): Z[j] += ns[k]*a
def evZ(u):
    v = mpf(0)
    for a in reversed(Z): v = v*u + a
    return v/D
def G0(u): return u*u - evZ(u)*exp(-u*u/2) - sum(mpf(a)/Dw*cos(mpf(b)/De*u) for a, b in zip(wn, en))
# minimum of G0 over [0, 14] (fine scan + golden refinement)
h = mpf(1)/4096; vals = []; u = mpf(0)
best = None
prev2 = None; prev1 = None; k = 0
us = []
UMAX = float(sys.argv[5]) if len(sys.argv) > 5 else 13
while u <= UMAX:
    g = G0(u); vals.append(g); us.append(u); u += h
mn = min(vals)
cands = [0] + [i for i in range(1, len(vals)-1) if vals[i] <= vals[i-1] and vals[i] <= vals[i+1]]
best = vals[0]
for i in cands:
    if i == 0: continue
    a, b = us[i-1], us[i+1]
    for _ in range(200):
        m1 = a + (b-a)*mpf('0.381966'); m2 = a + (b-a)*mpf('0.618034')
        if G0(m1) < G0(m2): b = m2
        else: a = m1
    best = min(best, G0((a+b)/2))
W = sum(mpf(a)/Dw for a in wn)
for U0 in range(8, 26):
    T = sum(abs(a)*mpf(U0)**j for j, a in enumerate(Z))/D*exp(-mpf(U0)**2/2)
    print('U0', U0, 'crude tail', nstr(T, 5), 'U0^2-rho-W', nstr(U0*U0 - 1 - W, 6), 'deg', len(Z)-1)
print('eta max', nstr(mpf(max(en))/De, 8), 'W', nstr(W, 8))
print('rho_opt (original) =', nstr(2*pi*lam, 25))
print('min_u [u^2 - K(u)] after rounding =', nstr(best, 25), ' (square: %s)' % nstr(best**2, 20))
json.dump({'N': N, 'D_exp': eD, 'ns': [str(v) for v in ns], 'Dw_exp': 40, 'De_exp': 40, 'wn': [str(v) for v in wn], 'en': [str(v) for v in en],
           'rho_max': nstr(best, 30)}, open(out, 'w'), indent=1)
print('wrote', out)
