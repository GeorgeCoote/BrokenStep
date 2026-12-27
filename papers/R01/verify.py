"""Check the planted step of R01: L^1_loc convergence of a cluster does not give uniform convergence near its hyperplane.
Usage: python -I -X utf8 papers/R01/verify.py   (standard library only, exact arithmetic)"""
from fractions import Fraction as F
s = lambda t: max(t, F(0))
def integral_abs(f, knots):   # f piecewise affine and >= 0 or of one sign between knots
    return sum(abs(f(a) + f(b)) / 2 * (b - a) for a, b in zip(knots, knots[1:]))
# One cluster of three neurons on (-1,1), all kinks -> 0, a = (n,-2n,n), theta = (1, 1/n), (1,0), (1,-1/n)
for n in (10, 100, 1000, 10**6):
    e = F(1, n)
    v = lambda x: n*s(x + e) - 2*n*s(x) + n*s(x - e)
    P = (n - 2*n + n, n*e - n*e)                       # P^n = sum a_i z_i, slope and constant
    L1 = integral_abs(v, [F(-1), -e, F(0), e, F(1)])
    off = max(abs(v(x)) for x in (F(-1), -e, e, F(1), F(1, 2), F(-1, 2)))
    print(f"n={n}: P^n={tuple(map(int, P))}, L1 norm={L1}, value off the strip={off}, value at 0={v(F(0))}, delta_n={e}")
    assert P == (0, 0) and L1 == e and off == 0 and v(F(0)) == 1
# Examples of Section 6
n = 1000; e = F(1, n)
h = lambda x: n*s(x + e) - n*s(x)
assert h(F(1, 2)) == 1 and h(F(-1, 2)) == 0
g = lambda x: (n + 1)*s(x + e) - n*s(x)
assert g(F(1, 3)) == F(1, 3) + 1 + e and g(F(-1, 3)) == 0
for x in (F(-1, 2), F(0), F(2, 3)):
    assert abs(x) == s(x) + s(-x) == 2*s(x) - x
print("Section 5 remark and Section 6 examples: ok")
