"""Exact tests for the 64 by 64 result in one_y.md."""

from fractions import Fraction as F
from itertools import product
from check_cubic import basic

h = F(1, 132000)
alpha = F("0.0506")
q = F


def numbers():
    u, v, w = map(q, (".235", ".375", ".516"))
    a, b, c = map(q, (".267", ".430", ".630"))
    g = q(".063")
    ell, m, r = map(q, (".025", ".044", ".070"))
    X, Y, Z = map(q, (".063", ".102", ".160"))
    L, M, R = map(q, ("5.1", "8.25", "13"))
    for T, t in [(L, X), (M, Y), (R, Z)]:
        assert T * T * h / alpha < t * t
    assert alpha * (L**2 - max(M - L, (R - L) / 3) ** 2) * h / alpha / 16 > h
    assert alpha * (min(M - L, M / 2) ** 2 - ((R - M) / 2) ** 2) * h / alpha / 4 > h
    assert min(R / 4, (R - L) / 3, (R - M) / 2) ** 2 * h / 2 > h

    def good(rate, lo, hi, terms):
        assert 0 <= lo < hi and rate * alpha * (hi**2 - lo**2) > terms * h

    good(1, max(m - ell, (r - ell) / 3), ell, 1)
    good(1, (r - m) / 2, min(m - ell, m / 2), 1)
    good(1, 0, min(r / 4, (r - ell) / 3, (r - m) / 2), 1)
    assert ell * 2 >= m and ell * 4 >= r
    assert a > u + ell and b > v + m and c > w + r
    allrows = [
        (F(1, 16), max(g, v - u, (w - u) / 3, a - u, (b - u) / 3, (c - u) / 7), u, 14),
        (
            F(1, 4),
            max(g, (w - v) / 2, (a - v) / 2, (b - v) / 6, (c - v) / 14),
            min(v / 2, v - u),
            14,
        ),
        (
            4,
            max(g, (a - w) / 4, (b - w) / 12, (c - w) / 28),
            min(w / 4, (w - u) / 3, (w - v) / 2),
            14,
        ),
        (F(1, 2), max(g, b - a, (c - a) / 3), a, 105),
        (F(1, 2), max(g, (c - b) / 2), min(b / 2, b - a), 25),
        (F(1, 2), g, min(c / 4, (c - a) / 3, (c - b) / 2), 14),
    ]
    for i, row in enumerate(allrows):
        good(*row)
        rate, lo, hi, terms = row
        print(
            "Step",
            i + 1,
            lo,
            hi,
            terms,
            "margin in h",
            float(rate * alpha * (hi**2 - lo**2) / h - terms),
        )
    assert all(
        x < y for x, y in [(u, v), (v, w), (u, a), (v, b), (w, c), (a, b), (b, c)]
    )
    # First and second occurrences of a denominator.
    threshold = q(".165")
    for i, loss in [(1, a), (2, b), (3, a), (4, c)]:
        assert loss + i * g <= 2 * i * threshold
        assert loss <= i * a
    assert g < threshold
    assert u + ell < q("1.5") * a and v + r < 2 * a and w + r < q("2.5") * a
    assert u + r < q("2.5") * a
    assert w + ell <= q(".541") and w + r < 2 * q(".541")
    one = q(".305") * a * a
    two = q(".305") * threshold**2 + q(".051") / 4 * (a * a + q(".541") ** 2)
    for terms, lim in [(13, q(".136"))]:
        total = (1024 * terms + 1) * h + one + two
        print("Common denominator plus h", terms, total, float(total))
        assert total < lim
    u0 = q("1.47")
    v0 = q(".20")
    assert 4 * alpha * 3 * (3 - 2 * q("1.37")) > q(".136")
    assert alpha * 3 * (3 - 2 * q(".60")) > q(".136")
    assert 4 * alpha * q("1.37") * (q("1.37") - 2 * v0) > 1125 * h
    assert 4 * alpha * ((3 - u0) ** 2 - (u0 - v0) ** 2) > q(".136")
    assert 2 * alpha * ((u0 - v0) ** 2 - v0**2) > q(".136")
    assert u0 >= 2 * v0 and 2 * (u0 - v0) <= 3 - v0
    assert u0 - a > 1 + Z and u0 - v > 1 + r
    k = q("1.071")
    assert k > 1 + r
    assert k + 4 * q(".09") < u0 and k < u0 - c + 12 * q(".064")
    good(4, q(".064"), q(".09"), 14)
    assert k + 2 * q(".19") < u0 and k - 2 * q(".126") < u0 - c
    good(1, q(".126"), q(".19"), 14)
    good(1, q(".04"), q(".09"), 14)
    assert 2 * alpha * (q("1.2") ** 2 - q(".3") ** 2) > q(".136")
    assert q(".60") - b - Z > 1 / F(4224000) * 2


def projected_counts():
    mixed = [set() for _ in range(3)]
    for u, i in product(range(1, 129), repeat=2):
        if u * i % 4:
            continue
        j = (u & -u).bit_length() - 1
        b = basic(j, i)
        a = (u * i // 4) % 32
        mixed[0].add((b, 0))
        mixed[1].add((b, a % 16 if a % 2 == 0 else -1))
        mixed[2].add((b, 0 if a % 4 else (1 if a % 8 else -1)))
    totals = [4 + len(s) + k for s, k in zip(mixed, [0, 64, 1])]
    print("Projected direction counts at most", totals)
    assert totals[0] == 12 and totals[1] <= 104 and totals[2] <= 20


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are active.")
    projected_counts()
    numbers()
    print("All one-auxiliary inequalities passed.")
