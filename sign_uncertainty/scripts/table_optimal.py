# Explicit version of Theorem C for DUAL-OPTIMAL measures, using only rigorous lower bounds R_lb <= A_s(d).
import math, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from constants import best_halfwidth, halfwidth, c_inf
def Rlb_general(d):   # BCK / GOS Thm 6 / CG (3.2): A_s(d) >= (Gamma(d/2+1)/2)^(1/d)/sqrt(pi), both signs
    return (math.gamma(d/2+1)/2)**(1/d)/math.sqrt(math.pi)
def Rlb_minus(d):
    # A_-(d) >= 1 (Poisson summation over Z^d + CG Prop 2.4); Edwin 2026: |B_r| >= (e/2)^(d/2)/4
    edwin = math.sqrt(math.e/(2*math.pi))*(math.gamma(d/2+1)/4)**(1/d)
    known = {1: 1.0, 8: math.sqrt(2), 24: 2.0}
    return max(1.0, Rlb_general(d), known.get(d, 0)) if d <= 12 else max(Rlb_general(d), edwin, known.get(d, 0))
print(' d  s   R_lb     Lam1     rho0   theta    lambda   C(rho0)=w(rho0)*rho0^gamma   [asymptotic C_d]   gamma')
for d in [2, 3, 4, 8, 12, 24]:
    g = (d-1)/(d+1)
    for s in [1, -1]:
        if s == 1:
            R0 = Rlb_general(d); Lam1 = 1.0
            if d == 12: R0 = math.sqrt(2)
        else:
            R0 = Rlb_minus(d); assert 4*math.pi*R0*R0 > d; Lam1 = d/(4*math.pi*R0*R0-d)
        for rho0 in [2.0, 3.0, 5.0, 10.0]:
            bw = best_halfwidth(d, s, rho0, R0, Lam1)
            if bw is None:
                print('%2d %+d  %.4f  %.4f  %5.1f   (hypotheses not met at this rho0)' % (d, s, R0, Lam1, rho0)); continue
            w, th, lam = bw
            # monotonicity check in rho with (theta, lambda) frozen
            vals = [halfwidth(d, s, r, th, lam, R0, Lam1)*r**g for r in [rho0*1.0, rho0*1.5, rho0*2, rho0*4, rho0*10, rho0*100]]
            mono = all(vals[i] >= vals[i+1]-1e-12 for i in range(len(vals)-1))
            print('%2d %+d  %.4f  %.4f  %5.1f   %.4f   %.2f     %.4f   (monotone in rho: %s)        [%.4f]   %.4f' % (d, s, R0, Lam1, rho0, th, lam, w*rho0**g, mono, c_inf(d)[0]*(4*math.pi)**(-g/2), g))
