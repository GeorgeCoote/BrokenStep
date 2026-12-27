"""Check the planted step of R02: z < 0 on Omega and uniform convergence do not make the neurons vanish on Omega.
Usage: python -I -X utf8 papers/R02/verify.py   (standard library only, exact arithmetic)"""
from fractions import Fraction as F
s = lambda t: max(t, F(0))
# Omega=(0,1), N=1, z_n(x) = -x + 1/n -> z(x) = -x < 0 on Omega; H = {0} misses Omega; a_n = 1
for n in (2, 10, 1000, 10**6):
    e = F(1, n); z = lambda x: -x + e
    inside = e / 2                                     # a point of Omega
    assert 0 < e < 1 and z(e) == 0                     # H_n meets Omega for every n, so the index stays in I
    assert 0 < inside < 1 and s(z(inside)) == e / 2 > 0   # neuron does not vanish on Omega
    D = F(1, 4)                                        # compact D=[1/4,3/4]: vanishes once 1/n < 1/4
    print(f"n={n}: sup|z_n-z|={e}, neuron at {inside} is {s(z(inside))}, neuron on D vanishes: {s(z(D)) == 0}")
    assert (s(z(D)) == 0) == (n >= 4)
print("ok: the claim on Omega fails for every n; the claim on compact D holds for large n")
