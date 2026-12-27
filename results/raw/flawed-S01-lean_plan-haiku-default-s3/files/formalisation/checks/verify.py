from sympy import *
t=symbols('t')
kappa=Rational(171393,40)
w0=(t+61)*(t-11)*(t-15)*(t-35)
q=(t-35)*((t-34)**2+71)
def plus(u): return u if u>0 else 0
# piecewise formulas from (4.4), (4.3) on each interval
P1=(t+61)*((t+64)*(t+21)-Rational(3087,40))
P2=t**3+146*t**2+2167*t-12705
P3=(t-11)*(t-15)*(t-77)
P4=(t-35)*((t-34)**2+71)
# Phi0 from (4.3) on interval [-64,-21]: (-21-t)_+ active, (-t)_+^2 active
seg1=q+1440*(21-t)-kappa*(-21-t)+249*t**2
seg2=q+1440*(21-t)-kappa*0+249*t**2   # [-21,0]
seg3=q+1440*(21-t)+0*t**2             # [0,21]
seg4=q                                  # [21,64]
print("seg1 == P1:", expand(seg1-P1)==0)
print("seg2 == P2:", expand(seg2-P2)==0)
print("seg3 == P3:", expand(seg3-P3)==0)
print("seg4 == P4:", expand(seg4-P4)==0)
print("P1 at -21 vs P2 at -21:", P1.subs(t,-21), P2.subs(t,-21))
print("P2 at 0 vs P3 at 0:", P2.subs(t,0), P3.subs(t,0))
print("P3 at 21 vs P4 at 21:", P3.subs(t,21), P4.subs(t,21))
print("Phi0(-21), Phi0(0):", P2.subs(t,-21), P2.subs(t,0))
print("P2 second derivative:", diff(P2,t,2), " = 6t+292?", expand(diff(P2,t,2)-(6*t+292))==0)
for a in [-61,11,15,35]:
    print("Phi0'(",a,")=", diff({-61:P1,11:P3,15:P3,35:P4}[a],t).subs(t,a), " omega0'=", diff(w0,t).subs(t,a))
# sign checks on sample grid
import numpy as np
f=lambdify(t,w0,'numpy')
def Phi(x):
    if x<=-21: return float(P1.subs(t,x))
    if x<=0: return float(P2.subs(t,x))
    if x<=21: return float(P3.subs(t,x))
    return float(P4.subs(t,x))
bad=[]
for x in np.linspace(-64,64,12801):
    if min(abs(x+61),abs(x-11),abs(x-15),abs(x-35))<1e-9: continue
    if Phi(x)*float(f(x))<=0: bad.append(x)
print("sign failures on grid:", bad[:10], len(bad))
print("sum roots, sum sq:", -61+11+15+35, 61**2+11**2+15**2+35**2)
print("kappa check:", kappa)
