"""Finite checks for (2), (5)–(7) and the exact bounds in obstruction.md.

Pairs represent a+b*t modulo m, where t*t = 1-t.  The arithmetic check
computes each scaled rational function using precision m*m, cancels m,
and compares the result with the predicted local direction modulo m.
"""

from fractions import Fraction as Q
from math import gcd, isqrt

ONE = (1, 0)
T = (0, 1)
ROOT = (1, 2)
BASE = (-1, 1)


def mul(x, y, m):
    a, b = x
    c, d = y
    return (a*c+b*d) % m, (a*d+b*c-b*d) % m


def power(x, j, m):
    out = ONE
    while j:
        if j & 1:
            out = mul(out, x, m)
        x = mul(x, x, m)
        j >>= 1
    return out


def scale(x, b, m):
    return x[0]*b % m, x[1]*b % m


def inv(x, m):
    a, b = x
    return scale((a-b, -b), pow(a*a-a*b-b*b, -1, m), m)


def fib(k, m):
    """Fast doubling with F_0=0, F_1=1."""
    a, b = 0, 1
    for digit in bin(k)[2:]:
        a, b = a*(2*b-a) % m, (a*a+b*b) % m
        if digit == "1":
            a, b = b, (a+b) % m
    return a


def initial_rank(p):
    a, b = 0, 1
    for u in range(1, p+2):
        a, b = b, (a+b) % p
        if a == 0:
            m = p
            while not fib(u, m*p):
                m *= p
            return u, m
    raise AssertionError(p)


def basic(u, m):
    # Compare the formal directions with F_u/F_{ju} and F_u * Q_{ju}.
    mm = m*m
    unit = fib(u, mm)//m
    zeta = power(T, u, m)
    if u % 2:
        assert mul(zeta, zeta, m) == (m-1, 0)
    else:
        assert zeta == (ONE if u % 4 else (m-1, 0))
    for j in range(1, 17):
        k = j*u
        ratio = unit*pow(fib(k, mm)//m, -1, m) % m
        assert (ratio, 0) == scale(power(zeta, j-1, m), pow(j, -1, m), m)
        if k % 4 == 2:
            half = fib(k//2, mm)
            lucas = (2*fib(k//2+1, mm)-half) % mm
            if u % 4 == 2:
                actual = unit*5*half*pow(2*(lucas//m), -1, m) % m
                assert actual == 2*pow(j, -1, m) % m
            else:
                assert gcd(lucas, m) == 1
    return zeta, unit


def auxiliary(u, m, zeta, unit):
    mm = m*m
    v = u//gcd(u, 128)
    factor = 128*v//u
    root = power(BASE, 4*v, m)
    order = u//gcd(u, 4*v)
    assert power(root, order, m) == ONE
    assert order == 1 or power(root, order//2, m) != ONE
    count = 0
    for j in range(1, 9):
        k = j*v
        a, b = power(BASE, 128*k, mm)
        assert (1-a) % m == b % m == 0
        denom = ((1-a)//m, -b//m)
        actual = mul(scale(ROOT, unit, m), inv(denom, m), m)
        predicted = inv(scale(zeta, factor*j, m), m)
        for other in range(1, 33):
            if (k-other) % 32:
                lhs = mul(actual, power(BASE, 4*k*other, m), m)
                rhs = mul(predicted, power(root, j*other, m), m)
                assert lhs == rhs
                count += 1
    return order, count


def constants():
    a, h = Q("0.0506"), Q(1, 132000)
    def bound(t):
        return (Q("0.305")*(Q("0.51")**2+Q(1, 4)) +
                Q("0.051")*(1-Q("0.51")**2))*t*t+Q("0.008")

    rows = [
        ("3", "1.24", 4, bound), ("3", "0.9", 1, bound),
        ("1.24", "0.60", 4, 19), ("1.24", "0.435", 2, bound),
        ("0.435", "0.209", Q(1, 16), 0),
        ("0.435", "0.209", Q(1, 2), 19),
        ("0.209", "0.089", Q(1, 16), 0),
        ("0.209", "0.089", Q(1, 2), 19),
    ]
    for w, t, r, b in rows:
        w, t = Q(w), Q(t)
        assert 0 < 2*t < w
        assert a*r*w*(w-2*t) > h+(bound(t) if b is bound else b*h)
    assert 992*h < Q("0.008")
    assert Q("0.02")*a*Q("0.43")**2 > 20*h
    delta = Q(1, 10**6)
    assert a*(((Q("0.089")-delta)/4)**2-delta**2) > 3*h
    assert Q(2, 4224000) < delta


def main():
    constants()
    primes, entries = 0, 0
    orders = set()
    for p in range(17, 4097, 2):
        if any(p % i == 0 for i in range(3, isqrt(p)+1, 2)):
            continue
        u, m = initial_rank(p)
        order, count = auxiliary(u, m, *basic(u, m))
        orders.add(order)
        entries += count
        primes += 1
    assert orders == {1, 2, 4, 8, 16, 32}
    print(f"Passed {primes} primes, {16*primes} basic ratios, "
          f"{entries} auxiliary coefficients and all scalar bounds.")


if __name__ == "__main__":
    main()
