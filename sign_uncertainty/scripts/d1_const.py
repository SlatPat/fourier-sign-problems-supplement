# d = 1: half-length w of an interval [rho-w, rho+w] that must meet supp nu (Theorem C1), rho large and finite rho.
import math, numpy as np
def w_d1(R0, Lam1, rho=None):
    best = None
    for b in np.linspace(0.02, 1.0, 197):
        for lam in np.linspace(0.02, 0.98, 97):
            bp = lam*b
            Dn = 1 - Lam1*math.exp(-math.pi*R0*R0*(1/b-1)) - (0 if rho is None else math.sqrt(b)*math.exp(-math.pi*b*rho*rho))
            if Dn <= 0: continue
            U = 1 + Lam1*math.exp(-math.pi*R0*R0*(1/bp-1)) + (0 if rho is None else math.sqrt(bp)*math.exp(-math.pi*bp*rho*rho))
            w = math.sqrt(math.log(lam**-0.5*U/Dn)/(math.pi*(1-lam)*b))
            if best is None or w < best[0]: best = (w, b, lam)
    return best
print('s=+1, R0=0.45 (GOS lower bound for A_+(1)), Lam1=1:  asymptotic', w_d1(0.45, 1.0))
for rho in [2, 3, 4, 6]:
    print('   rho =', rho, w_d1(0.45, 1.0, rho))
print('s=+1, R0=0.5:', w_d1(0.5, 1.0))
print('s=-1, R0=1, Lam1=1/(4pi-1): asymptotic', w_d1(1.0, 1/(4*math.pi-1)))
for rho in [2, 3, 4]:
    print('   rho =', rho, w_d1(1.0, 1/(4*math.pi-1), rho))
