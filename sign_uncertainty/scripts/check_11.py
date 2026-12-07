# Inequality (1.1): A_-(d) > sqrt(d/(4 pi)) for all d.
# d <= 12: A_-(d) >= 1 (Poisson over Z^d + CG Prop 2.4).   d >= 5: Edwin (Proc. AMS 2026, Thm 1.5):
#   |B_r| >= (1/4)(e/2)^(d/2) for r = A_s(d), i.e. r^2 >= (e/(2 pi)) (Gamma(d/2+1)/4)^(2/d); need 2e (Gamma(d/2+1)/4)^(2/d) > d.
# Stirling Gamma(x+1) > sqrt(2 pi x)(x/e)^x gives (Gamma(d/2+1)/4)^(2/d) > (d/(2e)) (sqrt(pi d)/4)^(2/d) >= d/(2e) iff pi d >= 16 (d >= 6).
import math
print('d<=12 via Z^d: 1 > sqrt(d/4pi)?', all(1.0 > math.sqrt(d/(4*math.pi)) for d in range(1, 13)), ' sqrt(12/4pi) = %.5f' % math.sqrt(12/(4*math.pi)))
vals = {d: 2*math.e*math.exp((2/d)*(math.lgamma(d/2+1)-math.log(4))) for d in range(5, 3000)}
print('d in [5,3000) via Edwin: all 2e(Gamma(d/2+1)/4)^(2/d) > d ?', all(v > d for d, v in vals.items()), ' d=5: %.5f  d=6: %.5f' % (vals[5], vals[6]))
