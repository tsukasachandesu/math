"""Exact finite checks for rectangular.md. Run with Python 3.10 or newer."""

from fractions import Fraction as Q
from functools import cache
from math import comb, isqrt, lcm

LIMIT = 52
F = [0, 1]
for _ in range(2 * LIMIT + 3):
    F.append(F[-1] + F[-2])

D, fact, S = [1], [1], [Q(0)]
for number in F[1:]:
    fact.append(fact[-1] * number)
    S.append(S[-1] + Q(1, number))
    D.append(lcm(D[-1], number))


@cache
def column(m, n):
    assert m >= n >= 1
    a, b = 0, Q(0)
    for k in range(n + 1):
        coeff, rem = divmod(
            fact[m + n - k], fact[m - k] * fact[n - k] * fact[k]
        )
        assert rem == 0
        if k % 4 in (1, 2):
            coeff = -coeff
        for i in range(m - k + 1, m + 1):
            assert coeff * D[k] % F[i] == 0
        a += coeff
        b += coeff * S[m - k]
    c = b - S[m] * a
    d = c - S[n] * a
    assert D[m] % b.denominator == 0
    assert D[n] % lcm(c.denominator, d.denominator) == 0
    return a, b, c, d


def determinant(first, second):
    return first[0] * second[1] - first[1] * second[0]


@cache
def harmonic(n, z):
    return sum((Q(z**j, j) for j in range(1, n + 1)), start=Q(0))


@cache
def classical(m, n, z):
    """Return J(z), K(z)."""
    j, k = 0, Q(0)
    for r in range(n + 1):
        term = comb(n, r) * comb(m + n - r, n) * (-z) ** r
        j += term
        k += term * harmonic(m - r, z)
    return j, k


def check_fourth_roots(m, n):
    # Evaluate the rational polynomials at 1 and -1.
    for z in (1, -1):
        j, k = classical(m, n, z)
        assert j and k
        remainder = k - harmonic(m, z) * j
        if n:
            assert remainder
            assert (remainder == j * harmonic(n, z)) == (z == 1)
    # Check divisibility by Z^2+1 over Q, using pairs for Gaussian rationals.
    def value(coeffs):
        return (
            sum((-1) ** (i // 2) * c for i, c in enumerate(coeffs) if i % 2 == 0),
            sum((-1) ** (i // 2) * c for i, c in enumerate(coeffs) if i % 2),
        )

    def product(left, right):
        a, b = left
        c, d = right
        return a * c - b * d, a * d + b * c

    coeffs = [comb(n, r) * comb(m + n - r, n) * (-1) ** r for r in range(n + 1)]
    h = [Q(0)] + [Q(1, r) for r in range(1, m + 1)]
    j = value(coeffs)
    k = value([
        sum(coeffs[i] * h[r - i] for i in range(min(n, r) + 1))
        for r in range(m + 1)
    ])
    assert j != (0, 0) and k != (0, 0)
    if n:
        x, y = product(j, value(h))
        diff = k[0] - x, k[1] - y
        assert diff != (0, 0)
        assert diff != product(j, value(h[: n + 1]))


def mod(value, modulus):
    return value.numerator * pow(value.denominator, -1, modulus) % modulus


def prime_powers(number):
    p = 2
    while p * p <= number:
        if number % p == 0:
            power = 1
            while number % p == 0:
                number //= p
                power *= p
            yield p, power
        p += 1 if p == 2 else 2
    if number > 1:
        yield number, number


def primary_factors():
    for u in range(3, LIMIT + 2):
        for p, modulus in prime_powers(F[u]):
            if p not in (2, 5) and D[u - 1] % p:
                # t^u = (-1)^(u-1) (F_u t - F_(u-1)).
                z = (-1) ** u * F[u - 1] % modulus
                assert pow(z, 4, modulus) == 1
                assert (z == 1) == (u % 4 == 2)
                yield u, p, modulus, z


def check_local(first, second, m, n, u, p, modulus, z):
    a, b = m // u, n // u
    j, k = classical(a, b, z)
    k = mod(k, modulus)
    for v in (first, second):
        assert (z * j * mod(F[u] * v[1], modulus) - k * v[0]) % modulus == 0
    for index, residue in (
        (1, k),
        (2, k - j * mod(harmonic(a, z), modulus)),
        (3, k - j * mod(harmonic(a, z) + harmonic(b, z), modulus)),
    ):
        den = lcm(first[index].denominator, second[index].denominator)
        expected = modulus
        while expected > 1 and residue % p == 0:
            expected //= p
            residue //= p
        assert den % expected == 0 and den % (expected * p) != 0


def main():
    factors = list(primary_factors())
    count, local, classical_count = 0, 0, 0
    for m in range(1, LIMIT + 1):
        if m <= 20:
            for n in range(m + 1):
                check_fourth_roots(m, n)
                classical_count += 1
        for n in range(1, m + 1):
            first, second = column(m, n), column(m + 1, n)
            assert determinant(first, second) == Q((-1) ** (m * n), F[m + 1])
            if n < m:
                assert determinant(first, column(m, n + 1)) == Q((-1) ** (m * n), F[n + 1])
            count += 1
            for u, p, modulus, z in factors:
                if isqrt(4 * (m + 1)) < u <= m + 1 and (m + 1) % u:
                    check_local(first, second, m, n, u, p, modulus, z)
                    local += 1
    print(f"OK: {count} rectangles, {classical_count} classical pairs, {local} local checks")


if __name__ == "__main__":
    main()
