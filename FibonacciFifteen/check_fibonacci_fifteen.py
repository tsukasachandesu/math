"""Python 3.10+. Rational certificates for (70), (71) and finite local tests.
All threshold comparisons use exact fractions. Floats are printed only for display.
"""
from fractions import Fraction as Q
from math import comb, isqrt


def arctan_inv(a, count=22):
    assert count % 2 == 0
    lo = sum(Q((-1)**i, (2*i+1)*a**(2*i+1)) for i in range(count))
    return lo, lo + Q(1, (2*count+1)*a**(2*count+1))


def log_bounds(x, count=30):
    assert x >= 1
    z = (x-1)/(x+1)
    lo = 2*sum(z**(2*j+1)/(2*j+1) for j in range(count))
    return lo, lo + 2*z**(2*count+1)/((2*count+1)*(1-z*z))


def constants():
    a, b = arctan_inv(5)
    c, d = arctan_inv(239)
    pi0, pi1 = 16*a-4*d, 16*b-4*c
    scale = 10**20
    v = isqrt(5*scale**2)
    low = log_bounds(Q(scale+v, 2*scale))[0]/log_bounds(Q(2))[1]
    high = log_bounds(Q(scale+v+1, 2*scale))[1]/log_bounds(Q(2))[0]
    z0 = sum(Q(1, j**3) for j in range(1, 1001))
    z1 = z0 + Q(1, 2*1000**2)
    for factor in (162, 384):
        print(factor, "times c:", float(factor*z0*low/pi1**2),
              float(factor*z1*high/pi0**2))

    th = Q(1, 20)
    W = Q(5)
    cost = sum((W**3 - max(0, W-(5-j)*(1+th))**3)/j**2
               for j in range(1, 5))
    real = 5*(4-th)**3/48

    def anti(x):
        return 25*x - 5*x*x - Q(13, 108)*x**3

    saved = 3*(anti(5*th)-anti(th))
    assert cost > saved > 0
    def value(pi, log2phi):
        C = cost/pi**2-real
        D = (C-saved/pi**2)/th
        A = log2phi*(D+2*th*(1+th)+4*th*th)
        return Q(64, 25)*A
    l, u = value(pi1, low), value(pi0, high)
    assert Q(33096307, 100000) < l < u < Q(33096308, 100000)
    assert u < 331 and 9*u/5 < 596
    print("subsequence upper constant:", float(u))
    print("uniform upper constant:", float(9*u/5))


def mul(a, b):
    # Arithmetic mod u^K, coefficients in Q.
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(len(a))]


def local_test(B, e, h, m):
    # Sharp counterexample G=u^m(V-psi0)^e at the truncation boundary.
    s, p = 0, 5
    while p < B:
        p *= 5
        s += 1
    assert p == B and 1 <= h <= e and 0 <= m < h*B
    stop = m+(e-h+1)*B
    psi = [Q(0)]+[Q(-5**s, j) for j in range(1, stop+1)]
    psi0 = [a if j < B else Q(0) for j, a in enumerate(psi)]
    assert all(a.denominator % 5 for a in psi0)
    gap = [x-y for x, y in zip(psi, psi0)]
    r = [Q(0)]*(stop+1)
    r[m] = Q(1)
    for k in range(1, e+1):
        r = mul(r, gap)
        ell = e-k
        if ell < h:
            assert all(x == 0 for x in r[:stop])
            if ell == h-1:
                assert comb(e, ell)*r[stop] != 0


def flag_test():
    # Check integer exponents in the row and column count in section 3.1.
    ntests = 0
    for e in range(1, 8):
        for n in range(1, 9):
            for W in range(n+2, (e+1)*(n+1)+1):
                for u in range(1, W+1):
                    # Largest pairing obtained by sorting both lists.
                    a = sorted((k//u for k in range(W)), reverse=True)
                    b = [j for j in reversed(range(e+1)) for _ in range(n+1)]
                    left = sum(min(x, y) for x, y in zip(a, b))
                    right = sum(min(max(0, W-r*u), (e-r+1)*(n+1))
                                for r in range(1, e+1))
                    assert left == right
                    ntests += 1
    print("finite flag tests:", ntests)


if __name__ == "__main__":
    constants()
    for args in ((5, 4, 1, 4), (5, 7, 3, 12), (25, 5, 2, 31)):
        local_test(*args)
    print("local tests:", 3)
    flag_test()
