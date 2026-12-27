"""Check the planted step of H02: |D N_eps| <= |D N| is false, and the clean bound holds.
Usage: python -X utf8 papers/H02/verify.py   (needs numpy and sympy)"""
import numpy as np, sympy as sp
x, y, e = sp.symbols("x y e", positive=True)
b = sp.Function("b")(x, y)
rho = sp.sqrt(x**2 + b**2 + e**2)
V = sp.Matrix([x, b])
bx, by = sp.diff(b, x), sp.diff(b, y)
# exact formula: D N_eps = (tangential part)/rho^3 + eps^2/rho^3 DV
rx = sp.diff(V / rho, x) - ((b - x*bx)*sp.Matrix([b, -x]) + e**2*sp.Matrix([1, bx])) / rho**3
ry = sp.diff(V / rho, y) - (x*by*sp.Matrix([-b, x]) + e**2*sp.Matrix([0, by])) / rho**3
print("identity residuals:", sp.simplify(rx).T, sp.simplify(ry).T)
print("int eps^2/(x^2+eps^2)^(3/2) over R:", sp.simplify(sp.integrate(e**2/(x**2+e**2)**sp.Rational(3, 2), (x, 0, sp.oo))*2))
# Example 8.1, b = x: DN = 0 off x = 0, but the integral of |D N_eps| over (-1,1)^2 does not vanish
def total(bf, bxf, byf, eps, n=4001, m=401):
    t = np.linspace(-1, 1, n); X = np.sign(t)*np.abs(t)**3; wx = np.gradient(X)
    Y = np.linspace(-1, 1, m); X, Y = np.meshgrid(X, Y)
    B, BX, BY = bf(X, Y), bxf(X, Y), byf(X, Y); r2 = X**2 + B**2 + eps**2
    a = ((B*(B-X*BX)+eps**2)**2 + (-X*(B-X*BX)+eps**2*BX)**2 + (-X*B*BY)**2 + (BY*(X**2+eps**2))**2)**.5 / r2**1.5
    return float((a*wx).sum()*2/m)
for eps in (1e-1, 1e-2, 1e-3):
    print(f"eps={eps:g}  b=x: int|DN|=0, int|DN_eps|={total(lambda X,Y:X, lambda X,Y:1+0*X, lambda X,Y:0*X, eps):.4f} (jump mass 4)",
          f" b=x+y: int|DN_eps|={total(lambda X,Y:X+Y, lambda X,Y:1+0*X, lambda X,Y:1+0*X, eps):.4f}")
