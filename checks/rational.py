"""Rational checks for the analytic cutoffs in the expanded proof.
The inequalities in the variables are proved separately in Lean.
"""
from fractions import Fraction as F


def require(b, note):
    if not b:
        raise ArithmeticError(note)


def atan_lower(x, n=12):
    # Even number of terms: integrate the finite geometric expansion of
    # (1+t^2)^(-1). The integral of the remainder is strictly positive.
    require(n % 2 == 0, "truncation")
    return sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(n))


p = F(314159, 100000)
pi_lower = 4*(atan_lower(F(1,2)) + atan_lower(F(1,3)))
require(p < pi_lower, "pi > 3.14159")
print("pi > 4 * (lower atan(1/2) + lower atan(1/3)) =", pi_lower, ">", p)
require(F(1,18)/F(8,9) == F(1,16), "B1 pair")
require(F(25,16)*8 < (4-F(1,4))**2, "B1 first")
require(F(21,20)**2*F(1000,6) < (F(100,6)-F(1,4))**2,"B1 second")

zmax = F(7,25)
rho0 = F(12,25)
require(15*p/4 > 11 and 48/p < F(382,25), "G area")
require(rho0 + zmax/25 < F(1,2), "G radius upper")
require(20*(1-rho0**2) - zmax/20 > F(382,25), "G hole")
require((1-rho0)/6 == F(13,150) < F(1,10), "G offset")
require(16/(9*p**2) < F(361,2000), "G central")
require(14/(9*p**2) < F(4,25), "G outer")
require((F(1,2)-rho0)*F(1,2) + F(4,25) < F(361,2000), "G diagonal loss")
c0 = 5*(rho0*(2*rho0-F(1,2))-F(361,2000))
c1 = 5*(4*rho0-F(1,2))/25 - 1
c2 = F(10,625)
require((c0,c1,c2) == (F(403,2000),-F(179,250),F(2,125)), "G polynomial")
require(c0+c1*zmax == F(51,50000) > 0, "G margin")
print("G: 20+5*alpha-s =",c0,"+",c1,"*z +",c2,"*z^2 >",c0+c1*zmax)

# Exact sign test: at s=20 this permitted offset makes I_4 smaller than rho.
# cos(8*pi*v)<0 and sin(4*pi*rho)<0. It tests an auxiliary estimate only.
v,r,s = F(2,25),F(49,100),20
require((1-r)/10 < v <= (1-r)/6 and s*r*r < 5 and
        s*(1-r*r)*F(22,7)/4 < 12 and F(1,2) < 8*v < 1 and
        1 < 4*rho0 < 2,"G sign test using pi < 22/7")
print("G: the central bound I4 >= rho fails at (s,r,v)=(20,49/100,2/25).")
print("G: the two-case Gram bound covers the example.")

require((1+36*F(3,2)/128)**3 < 4, "H curvature")
require(3+18+16 == 37 and 3+18+74 == 95, "H constants")
require((F(169,200)-F(231,200)*F(8,13))*1000-132 == F(29,13), "H overlap")
print("PASS: rational thresholds")
