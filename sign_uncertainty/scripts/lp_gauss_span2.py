# Same experiment as lp_gauss_span.py in other cases: threshold radius of the Gaussian span (float LP, NOT rigorous).
import numpy as np, math
from scipy.optimize import linprog
def run(d, s, R, avals, X=14.0, n=5000):
    xs = R + (X-R)*np.linspace(0, 1, n)**2
    amin = min(avals)
    # scaled columns:  G_a(x) e^{pi amin x^2}
    A = np.array([np.exp(-math.pi*(a-amin)*xs**2) + s*np.exp(-(d/2)*math.log(a) - math.pi*(1/a-amin)*xs**2) for a in avals]).T
    I = np.array([a**(-d/2) + s for a in avals])
    I = I/np.max(np.abs(I))
    res = linprog(I, A_ub=-A, b_ub=np.zeros(n), bounds=[(-1, 1)]*len(avals), method='highs')
    return -res.fun
def threshold(d, s, avals, lo, hi, tol=2e-3):
    # smallest R (on bisection) with clearly positive optimum
    while hi - lo > tol:
        mid = (lo+hi)/2
        if run(d, s, mid, avals) > 1e-6: hi = mid
        else: lo = mid
    return hi
for (d, s, exact, lo, hi) in [(1, -1, '1', 0.5, 1.6), (8, -1, 'sqrt2=1.41421', 0.9, 2.2), (12, 1, 'sqrt2=1.41421', 0.9, 2.2), (24, -1, '2', 1.2, 3.0),
                              (1, 1, 'unknown: 0.45 <= A <= 0.5558', 0.3, 1.2), (2, -1, 'conj (4/3)^(1/4)=1.07457', 0.6, 1.8), (3, 1, 'CG table 0.887864 (upper bd)', 0.5, 1.6)]:
    for m in [10, 20, 40]:
        avals = list(np.linspace(0.06, 0.985, m))
        print('d=%2d s=%+d  Gaussians=%2d  numerical threshold of the Gaussian span ~ %.4f    [A_s(d): %s]' % (d, s, m, threshold(d, s, avals, lo, hi), exact))
