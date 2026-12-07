# Numerical validation of Theorem C (Gaussian-shell bounds and gap statement) on explicit dual-feasible measures.
import math, sys
import numpy as np
from scipy import special
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from constants import kappa_d, e1coef, J3, halfwidth, best_halfwidth

def sigma(k, n): return sum(dd**k for dd in range(1, n+1) if n % dd == 0)
def rk_counts(d, N):
    # number of representations of n as sum of d squares, n <= N (theta^d coefficients)
    th = np.zeros(N+1, dtype=object); th[0] = 1
    m = 1
    while m*m <= N: th[m*m] += 2; m += 1
    out = np.zeros(N+1, dtype=object); out[0] = 1
    for _ in range(d):
        new = np.zeros(N+1, dtype=object)
        for i in range(N+1):
            if out[i] == 0: continue
            m = 0
            while i + m*m <= N:
                new[i+m*m] += out[i]*(1 if m == 0 else 2); m += 1
        out = new
    return out
def measure(name):
    if name == 'Z2':
        r = rk_counts(2, 6000); return 2, -1, [(math.sqrt(k), float(r[k])) for k in range(1, 6001) if r[k] > 0]
    if name == 'Z3':
        r = rk_counts(3, 3000); return 3, -1, [(math.sqrt(k), float(r[k])) for k in range(1, 3001) if r[k] > 0]
    if name == 'E8':
        return 8, -1, [(math.sqrt(2*j), 240.0*sigma(3, j)) for j in range(1, 1500)]
    if name == 'E6':
        return 12, 1, [(math.sqrt(2*j), 504.0*sigma(5, j)) for j in range(1, 1500)]

def psi(d, b, rho, t):
    nu = d/2 - 1
    z = 2*math.pi*b*rho*t
    return np.exp(-math.pi*b*(t-rho)**2)*math.gamma(nu+1)*(z/2)**(-nu)*special.ive(nu, z)

for name in ['Z2', 'Z3', 'E8', 'E6']:
    d, s, nu = measure(name)
    R0 = nu[0][0]
    rad = np.array([r for r, c in nu]); wt = np.array([c for r, c in nu])
    L1 = float(np.sum(wt*np.exp(-math.pi*rad**2)))
    Lam1 = 1.0 if s == 1 else d/(4*math.pi*R0**2 - d)
    print('== %s: d=%d s=%+d R0=%.4f  L(1)=%.6f  Lam1 used=%.6f' % (name, d, s, R0, L1, Lam1))
    kap = (d-1)/4
    worst_ratio = 0; fails = 0; ntest = 0
    for rho in np.linspace(max(2.0, R0+0.5), rad[-1]*0.5, 60):
        bw = best_halfwidth(d, s, rho, R0, Lam1)
        if bw is None:
            continue
        w, theta, lam = bw
        b = theta*(4*math.pi*rho*rho)**((d-1)/(d+1))
        # exact integral of psi_b against nu, in units of b^{-d/2}
        I = float(np.sum(wt*psi(d, b, rho, rad)))*b**(d/2)
        if s == 1: Lam0p, L1u = 1.0, 1.0
        else:
            x0 = max(1.0, d/(2*math.pi*R0*R0)); m0 = x0**(d/2)*math.exp(-math.pi*R0*R0*(x0-1)); Lam0p, L1u = max(0.0, Lam1*m0-1), Lam1
        E2 = kappa_d(d)*(Lam0p/kap + L1u*J3(kap, math.pi*R0*R0))/math.gamma(kap)*(4*math.pi*rho*rho)**(-kap)
        e1 = e1coef(d)*theta**((d+1)/4)
        tail = b**(d/2)*math.exp(-math.pi*b*rho*rho)
        lo, hi = 1 - e1 - E2 - tail, 1 + e1 + E2 + tail
        ok_bounds = lo <= I <= hi
        hit = np.any(np.abs(rad - rho) <= w)
        ntest += 1
        if not (ok_bounds and hit): fails += 1
        worst_ratio = max(worst_ratio, abs(I-1)/(e1+E2+tail))
        if ntest % 12 == 1:
            print('   rho=%7.3f  w=%.4f  w*rho^gamma=%.4f  b=%.3f  I/b^(-d/2)=%.5f in [%.4f, %.4f]: %s ; support point in shell: %s' % (rho, w, w*rho**((d-1)/(d+1)), b, I, lo, hi, ok_bounds, hit))
    print('   tests %d, failures %d, max |I-1|/(allowed error) = %.4f' % (ntest, fails, worst_ratio))
