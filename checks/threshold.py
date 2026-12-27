"""Exact interval test for a discontinuity of the auxiliary cap at W = 12.

For centered frames take r² = 1 - 12/(5π), s = t² in [20, 20.001].
Then W = 3s/5. In this entire interval the two uncorrected upper
bounds are both 12. Only at its left endpoint does the cap impose 11.
The fixed-mask theorem excludes dimension 12 throughout the interval.
"""
from fractions import Fraction as F
from math import isqrt


def check(test, name):
    if not test:
        raise ArithmeticError(name)


def partial(d, terms):
    return sum(F((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(terms))


def disk(m):
    return sum(isqrt(m-i*i) for i in range(1, isqrt(m)+1))


# atan(1/2)+atan(1/3)=π/4. Odd and even partial sums enclose each term.
lo, hi = (4*(partial(2, n)+partial(3, n)) for n in (12, 13))
check(F(314159, 100000) < lo < hi < F(314160, 100000), "pi enclosure")
s0, s1 = F(20), F(20001, 1000)
rmin2, rmax2 = 1-F(12,5)/lo, 1-F(12,5)/hi
ymin2, ymax2 = s0*rmin2, s1*rmax2
check(4 < ymin2 < ymax2 < 5 and s1 < 21, "floor boxes")
check(disk(20)-disk(4) == 12, "fill")
check(F(4472,1000)**2 < s0 < s1 < F(4473,1000)**2, "outer side")
check(F(2172,1000)**2 < ymin2 < ymax2 < F(2174,1000)**2, "hole side")
amin, amax = F(4472-2174,2000), F(4473-2172,2000)
check(2 < 4*amin**2 < 4*amax**2 < 10, "corner: only (1,1)")
check(1 < amin < amax < 2, "only transverse mode 1")
check(1 < ymin2*(1-1/amin**2) < ymax2*(1-1/amax**2) < 4, "longitudinal modes 0,1")
check(4*1 + 4*2 == 12, "cut")
check(3*s0/5 == 12 < 3*s1/5, "area trigger")
rho = F(12,25)
alpha = rho*(2*rho-F(1,2)) - F(361,2000)
check(rho**2 < rmin2 and s1 < 20 + 5*alpha == F(40403,2000), "frozen square")
print("W=12 at s=20. For 20 < s <= 20.001 the cap rises from 11 to 12.")
print("The fixed square still excludes dimension 12 up to s < 40403/2000.")
print("PASS: threshold jump")
