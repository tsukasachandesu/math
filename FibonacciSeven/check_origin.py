"""Exact small cases for the local interpolation theorem in origin.md.

The calculations use a fixed degree box. They check congruences for explicit
finite instances and make no assertion about asymptotics or global heights.
Run with Python 3.10+ using only the standard library.
"""

from fractions import Fraction as Q
from math import comb, inf, lcm


def v5(x):
    if not x:
        return inf
    n, d = abs(x.numerator), x.denominator
    v = 0
    while n % 5 == 0:
        n //= 5
        v += 1
    while d % 5 == 0:
        d //= 5
        v -= 1
    return v


def series_powers(series, top):
    """Powers 0,...,top, truncated to the length of series."""
    size = len(series)
    powers = [[Q(1)] + [Q()] * (size - 1)]
    for _ in range(top):
        last = powers[-1]
        powers.append([
            sum((last[i] * series[j - i] for i in range(j + 1)), Q())
            for j in range(size)
        ])
    return powers


def constraint_rows(branches, n, b):
    # Each branch gives a list of widths at z orders 0,1,... .
    size = max(map(len, branches.values()))
    fib = [0, 1]
    while len(fib) < size:
        fib.append(fib[-1] + fib[-2])
    for c, widths in branches.items():
        assert all(x >= y > 0 for x, y in zip(widths, widths[1:]))
        powers = series_powers([c] + [Q(1, a) for a in fib[1:size]], b)
        for j, width in enumerate(widths):
            for h in range(width):
                yield [
                    comb(k, h) * powers[k - h][j - i]
                    if k >= h and i <= j else Q()
                    for k in range(b + 1) for i in range(n + 1)
                ]


def integral_rows(rows):
    """Reduced pivot rows over Q whose entries are all 5-adically integral."""
    basis = {}
    for raw in rows:
        row = raw.copy()
        for p, old in basis.items():
            if row[p]:
                row = [a - row[p] * b for a, b in zip(row, old)]
        if not any(row):
            continue
        p = min(range(len(row)), key=lambda i: v5(row[i]))
        row = [a / row[p] for a in row]
        assert all(v5(a) >= 0 for a in row)
        for q, old in basis.items():
            if old[p]:
                basis[q] = [a - old[p] * b for a, b in zip(old, row)]
        basis[p] = row
    return basis


def check_box(branches, n, b, expected):
    rows = list(constraint_rows(branches, n, b))
    basis = integral_rows(rows)
    assert len(basis) == len(rows)
    exponents = []
    for d in range(n + 1):
        if any(v5(row[d]) < 1 for row in basis.values()):
            continue
        # z^d minus the correction in the pivot columns.
        vec = [Q(int(i == d)) for i in range((n + 1) * (b + 1))]
        for p, row in basis.items():
            vec[p] -= row[d]
        den = lcm(*(a.denominator for a in vec))
        assert den % 5
        vec = [int(den * a) * pow(den, -1, 5) for a in vec]
        assert all(a % 5 == int(i == d) for i, a in enumerate(vec))
        assert all(sum(a * c for a, c in zip(row, vec)) == 0 for row in rows)
        exponents.append(d)
    assert exponents == list(expected), exponents
    print(f"n={n}, B={b}, L={len(rows)}, feasible d={exponents}")


if __name__ == "__main__":
    check_box({Q(0): [1] * 15}, 5, 2, [5])
    check_box({Q(0): [2] * 4 + [1] * 11, Q(1, 5): [1] * 9}, 10, 5, [9, 10])
    check_box({Q(0): [1] * 19, Q(1, 25): [2] * 5 + [1] * 6,
               Q(1, 5**12): [1] * 12}, 10, 7, range(5, 11))
    cluster = {Q(0): [2] * 10 + [1] * 6, Q(5**9): [1] * 12,
               Q(-1, 5**12): [1] * 9}
    # A small box can fail: a reduction z^d requires every integral row
    # in the rational row space to have d-th component zero modulo 5.
    check_box(cluster, 10, 7, [])
    check_box(cluster, 15, 5, [15])
