import json, sys
from fractions import Fraction as Fr
from math import factorial
S='./'  # directory containing the auditLaue certificate files
def load(K):
    d=json.load(open(S+'upper_cert_K%d.json'%K)); a=[Fr(n,m) for n,m in d['a']]
    def H(n):
        c=[Fr(0)]*(n+1)
        for m in range(n//2+1): c[n-2*m]=Fr(factorial(n)*(-1)**m*2**(n-2*m),factorial(m)*factorial(n-2*m))
        return c
    R=[Fr(0)]*(2*K+1)
    for k in range(K+1):
        h=H(4*k); f=Fr(factorial(2*k),factorial(4*k))
        for i in range(2*k+1): R[i]+=a[k]*f*h[2*i]
    var=1+8*sum(k*a[k] for k in range(K+1))
    return a,R,var
def shift(p,a):
    # coefficients of p(a+s)
    n=len(p); q=list(p)
    for i in range(n-1):
        for j in range(n-2,i-1,-1):
            q[j]+=a*q[j+1]
    return q
def lower(q,h):
    return q[0]-sum((-c)*h**k for k,c in enumerate(q) if k>=1 and c<0)
def cert(R):
    # greedy breakpoints with dyadic-ish steps
    t=Fr(0); pts=[t]
    while True:
        q=shift(R,t)
        if all(c>=0 for c in q) and q[0]>0: break
        h=Fr(64)
        while lower(q,h)<=0:
            h/=2
            assert h>Fr(1,2**60)
        t+=h; pts.append(t)
    return pts
if __name__=="__main__":
    for K in (2,4,8,12):
        a,R,var=load(K)
        pts=cert(R)
        print("K=%d deg=%d var=%.10f lam=%.10f  intervals=%d last=%s  R0=%s"%(K,len(R)-1,float(var),float(var*var),len(pts),float(pts[-1]),float(R[0])))
        if K==2:
            print([str(c) for c in R]); print([float(c) for c in R]); print([str(p) for p in pts])
