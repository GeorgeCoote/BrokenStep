"""Numerical checks for H01's key: the displayed inequality in the flawed step is false.
Test h_M(y)=sin(M y)/M on [-1,1], r=1, L=1 (smooth, h(0)=0, max|h'|=1)."""
import numpy as np
from scipy.integrate import quad
F = lambda t: np.log1p(1/t**2)
c1 = 2*quad(F, 0, 1)[0]
c2 = np.sqrt(2*quad(lambda t: F(t)**2, 0, 1, limit=200)[0])
G = lambda t: quad(F, 0, t)[0]              # integral of F over (0,t)
for M in (1, 5, 10, 50, 200, 1000, 10000):
    # Exact sum over monotone pieces of integral_{J_j} F, J_j = h(I_j)
    k = int(np.floor(M/np.pi - 0.5)) + 1 if M > np.pi/2 else 0   # critical points in (0,1)
    top = G(1/M)
    lhs = 0.0
    if k == 0:
        lhs, lenJ = 2*G(np.sin(M)/M), 2*np.sin(M)/M
    else:
        # y from 0 to 1: 0->1/M, then (k-1) full swings of length 2/M, then the last partial piece
        s = (-1)**(k-1); end = np.sin(M)/M*s     # orient so that last critical value is +1/M
        last = top - np.sign(end)*G(abs(end)) if end != 0 else top
        lhs = 2*(top + (k-1)*2*top + last)
        lenJ = 2*(1/M + (k-1)*2/M + (1/M - end))
    print(f"M={M:6d} sum_j int_Jj F = {lhs:8.4f}   ||F||_2 (sum|J_j|)^(1/2) = {c2*np.sqrt(lenJ):7.4f}   sum|J_j| = {lenJ:.4f} (<=2)   final bound c2*sqrt2 = {c2*2**.5:.4f}")
# direct quadrature cross-check for M=10
M=10; pts=[i*np.pi/(2*M) for i in range(-6,7) if abs(i*np.pi/(2*M))<1]
e=[-1]+pts+[1]
print("direct M=10:", sum(quad(lambda y: abs(np.cos(M*y))*np.log1p(M**2/np.sin(M*y)**2),a,b,limit=200)[0] for a,b in zip(e,e[1:])))
