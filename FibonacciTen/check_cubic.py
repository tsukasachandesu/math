"""Exact finite checks for the cubic lattice estimates (Python 3.10+)."""

from dataclasses import dataclass
from fractions import Fraction as Q
import itertools

A = Q("0.0506")
U = Q("0.051")


@dataclass(frozen=True)
class Case:
    p: int
    nu: int
    h_inv: int
    a1: Q
    a2: Q
    b1: Q
    b2: Q
    J: int = 0

    @property
    def N(self):
        return self.p // 2

    @property
    def count(self):
        return 13 + self.N // 2 if self.nu == 4 else self.N**2 + 3 * self.N + 4

    @property
    def h(self):
        return Q(1, self.h_inv)

    @property
    def small(self):
        return self.nu == 4 or self.N == 4

    @property
    def loss(self):
        if self.small:
            return (Q(5, 100), Q(85, 1000), Q(135, 1000)), 70400 * self.h
        return (Q("5.1"), Q("8.25"), Q(13)), self.h / A

    @property
    def rates(self):
        if self.small:
            return Q(1, 2), Q(1, 2), Q(1, 2)
        return Q(2, self.N), min(Q(1, 2), Q(8, self.N)), Q(1, 2)

    def bounds(self):
        T = self.count
        (l, m, r), s2 = self.loss
        r1, r2, r4 = self.rates
        C = (3 * self.N + 9) * U / 2
        lin = (T + 1) * self.h
        extra = T * (T + 1) * self.h
        if self.J:
            assert self.nu == self.p
            R = (3 * self.N**2 + 6 * self.N) // 4
            extra = (self.J - 1) * R * self.h + C * (self.a1 / (self.J + 1)) ** 2
        quad = (T * (T + 1) + 1) * self.h + 2 * C * l * l * s2 + extra
        u, v, c, d = self.a1, self.a2, self.b1, self.b2
        sep = Q(1, 275 * self.nu * (self.p + 56))

        def mass(w, lo, hi):
            assert 0 <= lo < hi, (self, lo, hi)
            return w * A * (hi**2 - lo**2)

        assert 0 < l < m < r and l >= m / 2 and l >= r / 4
        assert r - m <= 2 * l and r - l <= 3 * l
        for rate, left, right in [
            (r1, max(m - l, (r - l) / 3), l),
            (r2, (r - m) / 2, min(m - l, m / 2)),
            (r4, 0, min(r / 4, (r - l) / 3, (r - m) / 2)),
        ]:
            assert mass(rate, left, right) * s2 > self.h
        z = Q("1.37")
        assert 0 < v <= Q(".65") and 2 * v <= u and z <= u
        assert mass(4, z, 3 - z) > quad
        assert mass(1, v, 3 - v) > quad
        assert mass(4, v, z - v) > lin
        assert mass(4, u - v, 3 - u) > quad
        assert mass(2, v, min(u - v, (3 - v) / 2)) > quad
        assert 0 < d < c < v and d - sep > 0 and (d - sep) ** 2 > r * r * s2
        lo1 = max(c - d, c / 3)
        lo2 = d / 2
        hi2 = min(c - d, (v - d) / 2)
        assert min(lo1, lo2) ** 2 > l * l * s2
        assert mass(r1, lo1, v - c) > lin
        assert mass(r2, lo2, hi2) > lin
        return lin, quad


def cases():
    def make(p, nu, h_inv, args, J=0):
        return Case(p, nu, h_inv, *map(Q, args.split()), J)

    for p, nu in [(8, 8)] + [(2**j, 4) for j in range(3, 11)]:
        args = (
            "1.55 .62 .30 .14"
            if p <= 128
            else "1.50 .47 .20 .08" if p <= 512 else "1.54 .335 .16 .05"
        )
        yield make(p, nu, 1100 * (p + 56), args)
    yield make(16, 16, 220000, "1.55 .56 .28 .128", 24)
    yield make(32, 32, 1400000, "1.50 .47 .19 .07", 34)
    yield make(64, 64, 10000000, "1.54 .335 .12 .022", 52)


def basic(j, k):
    """Integers or Gaussian integers, exactly represented at these sizes."""
    zeta = 1j if j == 0 else 1 if j == 1 else -1
    result = []
    for i in (1, 2, 4):
        if k % i:
            result.extend([0, 0, 0])
            continue
        m = k // i
        x = i * zeta ** (m % 4)
        if j == 0 and m % 2:
            result.extend([x, 0, 0])
        else:
            result.extend([0, x, 2 * i if j == 1 and m % 2 else 0])
    return tuple(result)


def labels(N, group):
    """The mixed directions with 4 | i*u (pure Fourier directions excluded)."""
    ans = set()
    for u in range(1, 4 * N + 1):
        j = (u & -u).bit_length() - 1
        for i in range(1, 4 * N + 1):
            if u * i % 4 == 0:
                ans.add((basic(j, i), u * i // 4 % (2 if group else N)))
    return len(ans)


def fourier(N):
    """Finite-field check only. The paper gives the characteristic-zero proof."""
    p = 97
    root = pow(5, 96 // N, p)
    assert pow(root, N // 2, p) == p - 1
    basis = {}

    def add(a, f):
        v = {
            (min(a, b), max(a, b)): pow(root, f * b, p) * (1 if a < b else -1) % p
            for b in range(N)
            if a != b
        }
        while v:
            k = min(v)
            if k not in basis:
                t = pow(v[k], -1, p)
                basis[k] = {i: t * x % p for i, x in v.items()}
                return
            t = v[k]
            for i, x in basis[k].items():
                v[i] = (v.get(i, 0) - t * x) % p
                if not v[i]:
                    del v[i]

    ranks = []
    for g in (1, 2):
        for a, f in itertools.product(range(0, N, g), range(g, N, g)):
            if a % (2 * g) or f % (2 * g):
                add(a, f)
        ranks.append(len(basis))
    if N == 32:
        add(4, 0)
    ranks.append(len(basis))
    assert ranks[-1] == N * (N - 1) // 2
    return ranks


def check():
    for n in (4, 8, 16, 32):
        assert labels(n, False) == 4 * n and labels(n, True) == 9
        print(f"N={n:2} Fourier ranks {fourier(n)}")
    for c in cases():
        lin, quad = c.bounds()
        print(
            f"p={c.p:4} nu={c.nu:2} h=1/{c.h_inv:<9} T={c.count:4}: "
            f"linear+h {float(lin):.8f}, quadratic+h {float(quad):.8f}"
        )
    print("All rational inequalities passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are active.")
    check()
