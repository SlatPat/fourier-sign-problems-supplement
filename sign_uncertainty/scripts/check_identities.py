# Sanity checks of the dual-measure statements on the exactly solved cases.
# nu = sum_j c_j * (normalised sphere measure of radius rho_j),  identity  nu + s nu^ = 1 + s delta_0.
from mpmath import mp, mpf, pi, exp, gamma, sqrt, besselj, besseli, log, quad, nsum, inf, cos
mp.dps = 30
def sigma(k, n):
    return sum(d**k for d in range(1, n+1) if n % d == 0)
def tau_list(N):
    # Ramanujan tau via product
    a = [0]*(N+1); a[0] = 1
    for n in range(1, N+1):
        for _ in range(24):
            for k in range(N, n-1, -1):
                a[k] -= a[k-n]
    return [0] + a[:N]   # tau(n) = coefficient of q^(n-1) in prod(1-q^n)^24
J = 400
tau = tau_list(J)
cases = {
 'd=1  s=-1 Poisson Z   ': (1, -1, [(mpf(n), mpf(2)) for n in range(1, 4000)]),
 'd=8  s=-1 E8          ': (8, -1, [(sqrt(2*j), mpf(240*sigma(3, j))) for j in range(1, J)]),
 'd=12 s=+1 E6 (CG)     ': (12, +1, [(sqrt(2*j), mpf(504*sigma(5, j))) for j in range(1, J)]),
 'd=24 s=-1 Leech       ': (24, -1, [(sqrt(2*j), mpf(65520)/691*(sigma(11, j) - tau[j])) for j in range(2, J)]),
}
def L(nu, a):
    return sum(c*exp(-pi*a*r*r) for r, c in nu)
def omega(d):
    return pi**(mpf(d)/2)/gamma(mpf(d)/2+1)
for name, (d, s, nu) in cases.items():
    print('==', name)
    R0 = nu[0][0]
    for a in [mpf('0.3'), mpf('0.5'), mpf('0.8'), mpf(1), mpf('1.7')]:
        lhs = L(nu, a) + s*a**(-mpf(d)/2)*L(nu, 1/a)
        rhs = a**(-mpf(d)/2) + s
        print('  a=%s  residual of Gaussian identity = %s' % (a, mp.nstr(lhs-rhs, 5)))
    L1 = L(nu, 1)
    if s == -1:
        bd = d/(4*pi*R0**2 - d)
        print('  L(1) = %s   bound d/(4 pi R0^2 - d) = %s   R0 = %s  sqrt(d/4pi) = %s' % (mp.nstr(L1, 10), mp.nstr(bd, 10), mp.nstr(R0,6), mp.nstr(sqrt(d/(4*pi)),6)))
    else:
        print('  L(1) = %s (must be 1)' % mp.nstr(L1, 15))
    # Landau-type remainder:  (nu(B_T) - omega_d T^d - s)/T^{d(d-1)/(d+1)}
    ex = mpf(d)*(d-1)/(d+1)
    worst = 0
    acc = mpf(0); k = 0
    Ts = [mpf(t)/4 for t in range(8, 100)]
    for T in Ts:
        if T > nu[-1][0]*0.95: break
        m = sum(c for r, c in nu if r <= T)
        q = (m - omega(d)*T**d)/T**ex
        worst = max(worst, abs(q))
    print('  sup over T in [2,%s] of |nu(B_T) - omega_d T^d| / T^(d(d-1)/(d+1)) = %s   (exponent %s)' % (mp.nstr(T,4), mp.nstr(worst, 6), mp.nstr(ex, 5)))
    # largest gap * rho^{(d-1)/(d+1)}
    g = 0
    for i in range(len(nu)-1):
        r1, r2 = nu[i][0], nu[i+1][0]
        g = max(g, (r2-r1)/2*((r1+r2)/2)**(mpf(d-1)/(d+1)))
    print('  sup_j (half-gap_j) * rho_j^((d-1)/(d+1)) = %s' % mp.nstr(g, 6))
