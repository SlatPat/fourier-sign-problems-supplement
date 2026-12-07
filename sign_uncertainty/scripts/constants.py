# Constants of the explicit gap theorem (Theorem C of notes_revsign.txt).
import math, functools
import numpy as np
from scipy import special, optimize
from mpmath import mp, mpf, besselj, findroot, diff, sqrt as msqrt, gamma as mgamma

@functools.lru_cache(None)
def kappa_d(d):
    """kappa_d = sup_{t>0} t^{(d-1)/2} |j_nu(t)|, j_nu(t) = Gamma(nu+1)(2/t)^nu J_nu(t), nu = d/2-1
               = Gamma(d/2) 2^nu sup_t sqrt(t)|J_nu(t)|.
       |nu| <= 1/2: sup = sqrt(2/pi) (Sonin: envelope of sqrt(t)J_nu increases to sqrt(2/pi)).
       nu > 1/2: maxima of |sqrt(t) J_nu(t)| decrease (Sonin-Polya), sup = first local maximum (computed with mpmath, 30 digits)."""
    mp.dps = 30
    nu = mpf(d)/2 - 1
    if nu <= mpf(1)/2:
        m = msqrt(2/mp.pi)
    else:
        f = lambda t: msqrt(t)*besselj(nu, t)
        t = nu; step = mpf('0.02'); prev = f(t)
        while True:
            t += step; cur = f(t)
            if cur < prev: break
            prev = cur
        t0 = findroot(lambda x: diff(f, x), t - step)
        m = f(t0)
        # numerical cross-check against a dense scan
        ts = np.linspace(0.01, 60*max(1.0, float(nu)), 400001)
        mm = np.max(np.sqrt(ts)*np.abs(special.jv(float(nu), ts)))
        assert mm <= float(m)*(1+1e-9), (d, mm, float(m))
    return float(mgamma(nu+1)*2**nu*m)

def e1coef(d):
    return kappa_d(d)*math.gamma((d+1)/4)/math.gamma(d/2)

def J3(kap, c):
    # int_0^inf g(v) e^{-c v} dv, g = v^{kap-1} (kap<=1) or (v+1)^{kap-1} (kap>1)
    if kap <= 1:
        return math.gamma(kap)*c**(-kap)
    return math.exp(c)*c**(-kap)*special.gammaincc(kap, c)*math.gamma(kap)

def halfwidth(d, s, rho, theta, lam, R0, Lam1):
    """Rigorous half-width w such that nu({ | |x|-rho | <= w }) > 0 (Theorem C), or None if hypotheses fail."""
    kap = (d-1)/4
    b = theta*(4*math.pi*rho*rho)**((d-1)/(d+1)); bp = lam*b
    if bp < 1: return None
    if s == 1:
        Lam0p, L1 = 1.0, 1.0
    else:
        x0 = max(1.0, d/(2*math.pi*R0*R0))
        m0 = x0**(d/2)*math.exp(-math.pi*R0*R0*(x0-1))
        Lam0p, L1 = max(0.0, Lam1*m0-1), Lam1
    E2 = kappa_d(d)*(Lam0p/kap + L1*J3(kap, math.pi*R0*R0))/math.gamma(kap)*(4*math.pi*rho*rho)**(-kap)
    e1 = e1coef(d)*theta**((d+1)/4)
    Dn = 1 - e1 - E2 - b**(d/2)*math.exp(-math.pi*b*rho*rho)
    if Dn <= 0: return None
    U = 1 + lam**((d+1)/4)*e1 + E2 + bp**(d/2)*math.exp(-math.pi*bp*rho*rho)
    arg = lam**(-d/2)*U/Dn
    return math.sqrt(math.log(arg)/(math.pi*(1-lam)*b))

def best_halfwidth(d, s, rho, R0, Lam1):
    best = None
    for e1 in np.linspace(0.01, 0.95, 95):
        theta = (e1/e1coef(d))**(4/(d+1))
        for lam in np.linspace(0.02, 0.98, 97):
            w = halfwidth(d, s, rho, theta, lam, R0, Lam1)
            if w is not None and (best is None or w < best[0]): best = (w, theta, lam)
    return best

def c_inf(d):
    best = None
    for e1 in np.linspace(0.005, 0.995, 199):
        theta = (e1/e1coef(d))**(4/(d+1))
        for lam in np.linspace(0.01, 0.99, 99):
            c = math.sqrt(math.log(lam**(-d/2)*(1+lam**((d+1)/4)*e1)/(1-e1))/(math.pi*(1-lam)*theta))
            if best is None or c < best[0]: best = (c, theta, lam, e1)
    return best

if __name__ == '__main__':
    print('ASYMPTOTIC CONSTANTS  (rho -> infinity):  half-width  w = C_d rho^{-gamma_d},  gamma_d = (d-1)/(d+1)')
    print(' d  gamma_d   kappa_d      e1coef      theta      lambda  e1     c_inf     C_d       count-constant 1/(2 C_d (1+gamma_d))')
    for d in [2, 3, 4, 5, 6, 8, 12, 16, 24, 28]:
        c, th, lam, e1 = c_inf(d)
        g = (d-1)/(d+1)
        Cd = c*(4*math.pi)**(-g/2)
        print('%2d  %.4f   %.6f   %.6f   %.5f   %.2f   %.3f  %.5f   %.5f   %.4f' % (d, g, kappa_d(d), e1coef(d), th, lam, e1, c, Cd, 1/(2*Cd*(1+g))))
