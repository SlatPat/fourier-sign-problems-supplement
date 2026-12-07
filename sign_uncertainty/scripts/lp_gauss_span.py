# Sanity experiment for Theorem 3.3 (A_s(d) = infimum over the Gaussian span E_0):
# d = 1, s = -1 (A_-(1) = 1 exactly).  For a radius R, maximise -I(e) over e = sum c_i G_{a_i}, |c_i| <= 1,
# subject to e(x_k) >= 0 on a grid of [R, X].  Positive optimum  <=>  (approximately) R is admissible for the span.
import numpy as np, math, sys
from scipy.optimize import linprog
d, s = 1, -1
def run(R, avals, X=14.0, n=6000):
    xs = R + (X-R)*np.linspace(0, 1, n)**2
    A = np.array([np.exp(-math.pi*a*xs**2) + s*a**(-d/2)*np.exp(-math.pi*xs**2/a) for a in avals]).T  # e(x_k) = A c
    amin = min(avals)
    scale = np.exp(math.pi*amin*xs**2)              # row scaling (positive), does not change the constraints
    I = np.array([a**(-d/2) + s for a in avals])
    res = linprog(I, A_ub=-(A*scale[:, None]), b_ub=np.zeros(n), bounds=[(-1, 1)]*len(avals), method='highs')
    c = res.x
    # true minimum of e on a much finer grid (to expose grid violations)
    xf = np.linspace(R, X, 200001)
    ef = sum(ci*(np.exp(-math.pi*a*xf**2) + s*a**(-d/2)*np.exp(-math.pi*xf**2/a)) for ci, a in zip(c, avals))
    return -res.fun, float(np.min(ef*np.exp(math.pi*amin*xf**2)))
for m in [8, 16, 30]:
    avals = list(np.linspace(0.08, 0.97, m))
    print('number of Gaussians', m)
    for R in [0.90, 0.97, 1.00, 1.03, 1.06, 1.10, 1.20, 1.40]:
        val, viol = run(R, avals)
        print('   R = %.2f   max(-I(e)) = %.3e    min of scaled e on fine grid = %.2e' % (R, val, viol))
