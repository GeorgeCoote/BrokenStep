"""Check the planted step of R03: neurons monotone along a segment do not give a monotone cluster.
Usage: python -I -X utf8 papers/R03/verify.py   (standard library only, exact arithmetic)"""
from fractions import Fraction as F
s = lambda t: max(t, F(0))
# Omega=(-1,1), one cluster, a=(n,-2n,n), kinks -1/n, 0, 1/n; z_1(x)=x, P=0, A=0, delta_n=1/n, x=0, x^pm = +-3/n
for n in (10, 1000, 10**6):
    e = F(1, n); a = (n, -2*n, n); b = (e, F(0), -e)
    v = lambda x: sum(ai * s(x + bi) for ai, bi in zip(a, b))
    grid = [F(j, 4*n) for j in range(-12, 13)]
    for ai, bi in zip(a, b):                           # every single neuron is monotone on the segment
        w = [ai * s(x + bi) for x in grid]
        assert w == sorted(w) or w == sorted(w, reverse=True)
    assert sum(a) == 0 and sum(ai*bi for ai, bi in zip(a, b)) == 0
    print(f"n={n}: v(x-)={v(-3*e)}, v(0)={v(F(0))}, v(x+)={v(3*e)}, L1 norm={e}")
    assert v(-3*e) == v(3*e) == 0 and v(F(0)) == 1
print("ok: every neuron is monotone, the sum is not, and uniform convergence fails")
