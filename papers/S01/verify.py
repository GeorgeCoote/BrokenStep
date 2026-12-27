"""Exact checks for S01. Usage: python -X utf8 papers/S01/verify.py   (needs sympy)"""
import random
import sympy as sp
R = sp.Rational
t = sp.symbols("t")
pos = lambda e: sp.Max(e, 0)
q = (t-35)*((t-34)**2+71)
kap = R(171393, 40)
T0 = [R(-61), R(11), R(15), R(35)]
w = lambda y: sp.prod([t-a for a in y])
w0 = w(T0)
# (4.1), sigma, pieces (4.4), derivatives (4.5)
assert sp.expand(sp.diff(w0, t, 3)-24*t) == 0 and sp.expand(sp.diff(w0, t, 2)-12*(t**2-441)) == 0
raw = [q+1440*(21-t)-kap*(-21-t)+249*t**2, q+1440*(21-t)+249*t**2, q+1440*(21-t), q]
pcs = [(t+61)*((t+64)*(t+21)-R(3087, 40)), t**3+146*t**2+2167*t-12705, (t-11)*(t-15)*(t-77), q]
assert all(sp.expand(a-b) == 0 for a, b in zip(raw, pcs))
assert pcs[1].subs(t, -21) == -3087 and pcs[1].subs(t, 0) == -12705
ends = [(-64, -21), (-21, 0), (0, 21), (21, 64)]
for p, (a, b) in zip(pcs, ends):       # sign of Phi0*omega0 on each piece: exact root isolation
    prod = sp.Poly(sp.expand(p*w0), t)
    roots = [r for r in sp.real_roots(prod) if a <= r <= b]
    assert all(r in T0 for r in roots), roots
    for r in sorted(set([a, b]+roots))[:-1]:
        nxt = min(x for x in [b]+roots if x > r)
        assert prod.eval((R(r)+nxt)/2) > 0
print("Phi0*omega0 > 0 on [-64,64] off the roots; pieces and constants exact")
print("Phi0' :", [sp.diff(p, t).subs(t, r) for p, r in zip([pcs[0], pcs[2], pcs[2], q], T0)], " omega0':", [sp.diff(w0, t).subs(t, r) for r in T0])
def musig(y):
    m = sum(y)/4
    return m, sp.sqrt(sum((a-m)**2 for a in y)/12)
def Psi(y, x):
    m, s = musig(y)
    return q.subs(t, x)+1440*pos(m+s-x)-kap*pos(m-s-x)+249*pos(m-x)**2
# planted step: y4 = 35+eps, others fixed. Psi_y still vanishes at 35, omega_y at 35+eps
for eps in (R(1, 2), R(1, 100), R(1, 10**6)):
    y = T0[:3]+[35+eps]; x = 35+eps/2
    a, b = sp.simplify(Psi(y, x)), w(y).subs(t, x)
    assert a > 0 > b
    print(f"eps={eps}: Psi_y({x}) = {sp.N(a, 5)} > 0 > omega_y = {sp.N(b, 5)}")
# repaired certificate at random y near tau (floating point, 4000 points)
random.seed(1)
import numpy as np
X = np.linspace(-64, 64, 4001); worst = 1e9
for _ in range(200):
    y = np.array([float(a) for a in T0])+np.array([random.uniform(-.05, .05) for _ in range(4)])
    m = y.mean(); s = (((y-m)**2).sum()/12)**.5
    P = lambda x: (x-35)*((x-34)**2+71)+1440*np.maximum(m+s-x, 0)-float(kap)*np.maximum(m-s-x, 0)+249*np.maximum(m-x, 0)**2
    c = np.linalg.solve(np.vander(y, 4), P(y))
    ratio = (P(X)-np.polyval(c, X))/np.prod(X[:, None]-y, axis=1)
    worst = min(worst, ratio.min())
print("repaired certificate: min Phi_y/omega_y over 200 random y within 0.05:", worst)
assert worst > 0
# Theorem 1.1(a), n = 3: run the construction on random cubics and check every condition exactly enough
def cubic(r):
    r = np.sort(r); flip = r[1] < r.mean()
    if flip: r = -r[::-1]
    mu = r.mean(); s = ((r-mu)**2).sum()/6; s = s**.5; m1, m2 = mu-s, mu+s
    assert r[0] < m1 < r[1] < m2 < r[2]
    eta = .5*min(r[0]+1, m1-r[0], r[2]-m2, 1-r[2])
    N = 400001; x = np.linspace(-1, 1, N); h = x[1]-x[0]
    hat = lambda a, b, c: np.interp(x, [a, b, c], [0, 1, 0], 0, 0)
    I = lambda f: float((f[1:]+f[:-1]).sum()*h/2)
    B1 = hat(r[0]-eta, r[0], r[0]+eta)/eta; B3 = hat(r[2]-eta, r[2], r[2]+eta/2)*4/(3*eta)
    left = (x < mu)
    d1, d3 = I((mu-x)*B1), I((x-mu)*B3); assert s < d3 < d1
    M = lambda B: I((x-mu)*(I(B*left)*B1-B+I(B*~left)*B3))
    de = min(r[1]-m1, m2-r[1])
    for k in range(1, 14):
        Bp = hat(r[1]-de/2**k, r[1], m2); Bq = np.interp(x, [m1, m1+de/2**k, m2-de/2**k, m2], [0, 1, 1, 0], 0, 0)
        if M(Bp) > 0 > M(Bq): break
    else: raise AssertionError((r, M(Bp), M(Bq)))
    lam = M(Bp)/(M(Bp)-M(Bq)); B = (1-lam)*Bp+lam*Bq
    v = I(B*left)*B1-B+I(B*~left)*B3
    cum = lambda f: np.concatenate([[0], np.cumsum((f[1:]+f[:-1])*h/2)])
    O1 = cum(v); O0 = cum(O1); W = np.poly(r); sc = abs(v).max(); tol = 1e-3
    ok = [(-np.gradient(v, h)*np.polyval(W, x)).min() > -tol*sc/eta, (v*np.polyval(np.polyder(W), x)).min() > -tol*sc,
          (-O1*np.polyval(np.polyder(W, 2), x)).min() > -tol*abs(O1).max(), O0.min() > -tol*O0.max(), abs(O0[-1]) < tol*O0.max(), O0.max() > 0]
    assert all(ok), (r, ok)
rng = np.random.default_rng(2); k = 0
while k < 60:
    r = np.sort(rng.uniform(-.97, .97, 3))
    if min(np.diff(r)) > .05: cubic(r); k += 1
cubic(np.array([-.5, 0, .5]))
print("degree-3 construction verified on 61 cubics")
# example: P_3^(7/2,7/2) is a multiple of x^3 - x/4, mirror (1-x^2)^(13/2)
J = sp.expand(sp.jacobi(3, R(7, 2), R(7, 2), t)); assert sp.simplify(J/sp.LC(J, t)-(t**3-t/4)) == 0
g = (1-t**2)**R(13, 2); om = t**3-t/4
for s_ in range(4):
    e = sp.simplify((-1)**(3-s_)*sp.diff(g, t, 3-s_)*sp.diff(om, t, s_)); assert min(e.subs(t, R(i, 50)) for i in range(-49, 50)) >= 0
print("Jacobi example verified")
