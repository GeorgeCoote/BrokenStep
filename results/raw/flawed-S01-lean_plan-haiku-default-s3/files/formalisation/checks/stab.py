import numpy as np
from math import sqrt
kappa=171393/40
def q(t): return (t-35)*((t-34)**2+71)
def pl(u): return np.maximum(u,0.0)
def roots_poly(y):
    return lambda t: np.prod([t-yi for yi in y],axis=0)
def params(y):
    mu=sum(y)/4; s=sqrt(sum((yi-mu)**2 for yi in y)/3)  # 12 sigma^2 = sum (y_i-mu)^2 -> sigma^2 = sum/12
    s=sqrt(sum((yi-mu)**2 for yi in y)/12)
    return mu,s
def Psi(y,t):
    mu,s=params(y)
    return q(t)+1440*pl(mu+s-t)-kappa*pl(mu-s-t)+249*pl(mu-t)**2
for y in [(-61.01,11,15,35),(-61,11.01,15,35),(-61,11,15.01,35),(-61,11,15,34.99),(-60.99,11,15,35.01)]:
    t=np.linspace(-64,64,2000001)
    w=roots_poly(y)(t); P=Psi(y,t)
    # check for each root whether Psi and w have same sign except finitely many pts
    bad=t[(P*w<=0)]
    # locate near-root sign mismatch intervals
    near=[(b) for b in bad if min(abs(b-yi) for yi in y)<5]
    print(y, "sign-mismatch count:", len(bad), "near roots:", len(near), (near[0],near[-1]) if near else None)
    # zero of Psi near each root
    for yi in y:
        m=(t>yi-2)&(t<yi+2)
        idx=np.where(np.sign(P[m][:-1])!=np.sign(P[m][1:]))[0]
        if len(idx): print("   Psi zero near",yi,"at", t[m][idx[0]])

print("---- repaired certificate Phi_y = Psi_y - Q_y, Q_y in P3 interpolating Psi_y at y_i ----")
for y in [(-61.01,11,15,35),(-61,11.01,15,35),(-61,11,15.01,35),(-61,11,15,34.99),(-60.99,11,15,35.01)]:
    V=np.vander(np.array(y),4)           # cubic interpolation
    c=np.linalg.solve(V,Psi(y,np.array(y)))
    t=np.linspace(-64,64,2000001)
    Q=np.polyval(c,t)
    P=Psi(y,t)-Q
    w=roots_poly(y)(t)
    m=np.ones_like(t,bool)
    for yi in y: m&=np.abs(t-yi)>1e-4
    bad=t[(P*w<=0)&m]
    print(y,"mismatch off-root grid points:",len(bad), " max|Q| on I:",np.max(np.abs(Q)))
