"""Exact finite checks for heights.md, using only the Python standard library."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt, lcm


def squared_norm(x):
    return sum(t * t for t in x)


def height(x):
    return max(map(abs, x))


def primitive(x):
    g = gcd(*x)
    assert g > 0
    return tuple(t // g for t in x)


def valuation(a):
    if not a:
        return float("inf")
    v = 0
    while a % 5 == 0:
        a //= 5
        v += 1
    return v


def minors(x, y):
    return [x[i] * y[j] - x[j] * y[i] for i, j in combinations(range(len(x)), 2)]


def test_fibonacci_line(n, b):
    """The kernel of [z^k]P(z,f)=0 for k<=2n and deg_Y P<=1."""
    fib, fact = [0, 1], [1, 1]
    for i in range(2, 2 * n + 1):
        fib.append(fib[-1] + fib[-2])
        fact.append(fact[-1] * fib[i])
    # Formula (22); the coefficient of z^n Y is a unit up to sign.
    q = [(-1) ** (k * (k + 1) // 2) *
         Q(fact[2 * n - k], fact[n - k] ** 2 * fact[k])
         for k in range(n + 1)]
    assert all(x.denominator == 1 for x in q)
    conv = [sum((q[k] / fib[i - k] for k in range(min(i, n + 1))), Q(0))
            for i in range(2 * n + 1)]
    assert not any(conv[n + 1:])
    # Check rank by the tail rows; the first n+1 rows solve for the constant part.
    rows = [[Q(1, fib[i - k]) for k in range(n)] for i in range(n + 1, 2 * n + 1)]
    for k in range(n):
        pivot = next(i for i in range(k, n) if rows[i][k])
        rows[k], rows[pivot] = rows[pivot], rows[k]
        for i in range(k + 1, n):
            s = rows[i][k] / rows[k][k]
            rows[i] = [x - s * y for x, y in zip(rows[i], rows[k])]
    coeff = [-x for x in conv[:n + 1]] + q
    d = lcm(*(x.denominator for x in coeff))
    p = primitive([int(d * x) for x in coeff])
    u = primitive([x * 5 ** b for x in p[:n + 1]] + list(p[n + 1:]))
    size, period = len(p), 5 ** (b + 1)
    residues = [sum(u[j * (n + 1) + i] for i in range(a, n + 1, period)) % 5
                for j in (0, 1) for a in range(period)]
    # For a primitive rank-one generator the row space is exactly u^perp.
    dist = Q(max(min(x, 5 - x) for x in residues), sum(map(abs, u)))
    if not dist:
        return False  # the full line fails, and H_* is infinite
    assert Q(2, 5 * size ** 2 * 5 ** b) <= height(p) * dist
    assert height(p) * dist <= 10 * size ** 2 * 5 ** b
    # 2^theta is the length of the primitive vector in the unscaled lattice.
    assert height(p) ** 2 <= squared_norm(p) <= size * height(p) ** 2
    return True


def toy(u, v, s, t, b):
    """P=a+(ua+vc)z^B + (c+(sa+tc)z^B)Y, B=5^(b+1)."""
    def vec(a, c):
        return a, u * a + v * c, c, s * a + t * c

    def scaled(x):
        # Invertible integral change from z^B to z^B-1 after scaling.
        a, d, c, f = x
        return 5 ** b * (a + d), 5 ** b * d, c + f, f

    def good_line(x):
        w = primitive(scaled(x))
        return bool(w[0] % 5 or w[2] % 5)

    x, y = vec(1, 0), vec(0, 1)
    pairs = list(combinations(range(4), 2))
    dets = minors(scaled(x), scaled(y))
    if min(valuation(a) for a, (i, j) in zip(dets, pairs)
           if i in (0, 2) or j in (0, 2)) != min(map(valuation, dets)):
        return None  # condition (43) fails even on the full plane

    area2 = squared_norm(minors(x, y))
    # Every candidate of norm <= sqrt(area2) has both |a|,|c| <= this bound.
    # Larger primitive lines have area2/length2 < 1 <= lambda_1^2.
    k = max(isqrt(area2), height(x), height(y))
    seen = []
    for a, c in product(range(-k, k + 1), repeat=2):
        if gcd(a, c) != 1 or (a, c) < (0, 0):
            continue
        z = vec(a, c)
        seen.append((height(z), squared_norm(z), good_line(z)))
    seen.sort()
    # Distinct primitive representatives here have distinct rational spans.
    h0 = seen[0][0]
    hstar = h0 if seen[0][2] else seen[1][0]

    # Independently find the first individual good vector, beyond k if needed.
    limit = (5 * 2 * 5 ** b * hstar) // 2
    good = min((h for h, _, ok in seen if ok), default=limit + 1)
    if good > k:
        stop = min(limit, good - 1)
        good = min((height(vec(a, c))
                    for a, c in product(range(-stop, stop + 1), repeat=2)
                    if max(abs(a), abs(c)) > k and gcd(a, c) == 1
                    and good_line(vec(a, c))), default=good)
    assert h0 <= hstar <= good <= limit

    # In rank two compute 2^(4 theta) by (55), comparing integers and rationals.
    lam2 = min(l2 for _, l2, _ in seen)
    beta4 = min(lam2 ** 2, area2)  # W=0 and a one- or two-dimensional extension
    bad = [l2 for _, l2, ok in seen if not ok]
    if bad:
        beta4 = max(beta4, Q(area2, min(bad)) ** 2)

    # Lower convex hull. If it has a genuine vertex in dimension 1, inspect
    # the minimizing line. Otherwise the plane is the first nonzero block.
    if lam2 ** 2 >= area2:
        hull4 = area2
    else:
        lines = [ok for _, l2, ok in seen if l2 == lam2]
        assert len(lines) == 1
        hull4 = lam2 ** 2 if lines[0] else Q(area2, lam2) ** 2
    assert hull4 == beta4
    size = 2 * (5 ** (b + 1) + 1)
    assert beta4 <= size ** 2 * hstar ** 4
    assert hstar ** 4 <= 2 ** 4 * beta4
    return h0, hstar, good


def main():
    lines = [test_fibonacci_line(n, b) for n in range(1, 31) for b in (0, 1)]
    assert any(lines)
    planes = [toy(*p, b) for p in product((-2, -1, 0, 1, 2), repeat=4)
              for b in (0, 1)]
    finite = [r for r in planes if r is not None]
    assert len(finite) < len(planes)
    assert any(a < h for a, h, _ in finite)
    assert any(h < g for _, h, g in finite)
    print("Fibonacci lines:", len(lines), "finite:", sum(lines))
    print("Rank-two planes:", len(planes), "finite:", len(finite),
          "H0 < H*:", sum(a < h for a, h, _ in finite),
          "H* < H_good:", sum(h < g for _, h, g in finite))


if __name__ == "__main__":
    main()
