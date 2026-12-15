"""有限例で消滅次数・係数・剰余類を独立に検算する。Python 3.10 以上。

これは OrbitTest の漸近的な存在条件を証明するプログラムではない。
辞書のキー (i, j) は z^i Y^j に対応する。
"""

from fractions import Fraction
from math import comb, factorial, isqrt


def rank(p):
    if p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError("p must be prime")
    a, b = 0, 1
    for u in range(1, p * p + 1):
        a, b = b, (a + b) % p
        if a == 0:
            return u
    raise ArithmeticError("Fibonacci pair did not return")


def expansion(P, top):
    """P(z,f(z)) mod z^(top+1), evaluated using rational Horner arithmetic."""
    f = [Fraction(0)]
    a, b = 0, 1
    for _ in range(top):
        a, b = b, a + b
        f.append(Fraction(1, a))
    v = [Fraction(0)] * (top + 1)
    for j in reversed(range(1 + max(j for _, j in P))):
        for k in reversed(range(top + 1)):
            v[k] = P.get((k, j), 0) + sum(f[i] * v[k - i] for i in range(1, k + 1))
    return v


def folded(P, p, u):
    g = {}
    for (i, j), c in P.items():
        key = (i % u, j)
        g[key] = (g.get(key, 0) + c) % p
    return {k: v for k, v in g.items() if v}


def check(P, n, e, D, r, p):
    u = rank(p)
    assert p > 5 and u % 4 != 2
    assert n >= D * e * r and min(D, e, r) > 0
    assert all(0 <= i <= n and 0 <= j <= e and isinstance(c, int)
               for (i, j), c in P.items())
    mass = sum(map(abs, P.values()))
    assert mass <= 2 ** (e * r * r)
    v = expansion(P, 2 * n + 1)
    assert not any(v[:2 * n + 1])
    residues = folded(P, p, u)
    assert residues
    print(f"n={n}, e={e}, D={D}, r={r}, p={p}, u={u}, mass={mass}, "
          f"[z^{2*n+1}]={v[-1]}, nonzero residues={len(residues)}")


def product(P, Q):
    g = {}
    for (i, j), c in P.items():
        for (a, b), d in Q.items():
            g[i+a, j+b] = g.get((i+a, j+b), 0) + c*d
    return g


def check_examples():
    # (z-1) z^4 Y^5 ((1-z)Y-z)^2.  P(1,Y) vanishes even over Z.
    H = {(0, 1): 1, (1, 1): -1, (1, 0): -1}
    P = product({(5, 5): 1, (4, 5): -1}, product(H, H))
    assert not folded(P, 7, 1)
    check(P, 7, 7, 1, 1, 7)
    # A lattice-reduction witness. Rows i = 4,...,14, columns j = 0,...,7.
    rows = [
        [0, 0, 0, 0, 0, 0, 0, -8],
        [0, 0, 0, 0, 0, 0, 24, 10],
        [0, 0, 0, 0, 0, -12, -18, 15],
        [0, 0, 0, 0, -20, -6, 9, -26],
        [0, 0, 0, 0, 10, -75, -65, 23],
        [0, 0, 48, 30, 27, 62, 71, -48],
        [0, -44, -30, 57, 133, -70, 1, 69],
        [12, -2, -33, -90, 57, 72, -5, -48],
        [6, 3, 13, -14, -9, -71, -12, 11],
        [-3, -26, -56, -70, -28, -21, 6, 1],
        [-1, -11, -30, -9, 54, 30, 3, 0],
    ]
    Q = {(i, j): c for i, row in enumerate(rows, 4) for j, c in enumerate(row)}
    check(Q, 14, 7, 1, 2, 7)
    assert not folded(product(Q, {(8, 0): 1, (0, 0): -1}), 7, 8)


def check_difference():
    """p=7. All values of Y^7+Y reduce to zero on this line, but D_7 does not.

    Use the orbit of the difference equation with initial value zero, so it
    involves no assumption on S. Work modulo 49 before dividing by 7!.
    Elements a+bt with t^2=1-t are stored as (a,b).
    """
    p, u = 7, rank(7)
    modulus = p*p

    def add(x, y):
        return tuple((a+b) % modulus for a, b in zip(x, y))

    def scale(c, x):
        return tuple(c*a % modulus for a in x)

    def mul(x, y):
        a, b = x
        c, d = y
        return (a*c+b*d) % modulus, (a*d+b*c-b*d) % modulus

    def inv(x):
        a, b = x
        norm = a*a-a*b-b*b
        return scale(pow(norm, -1, modulus), (a-b, -b))

    def power(x, n):
        y = (1, 0)
        for _ in range(n):
            y = mul(y, x)
        return y

    t, q, s = (0, 1), (-1, 1), (1, 2)
    x, y = t, (0, 0)
    values = []
    for _ in range(p+1):
        for _ in range(u):
            v = mul(mul(s, x), inv(add((1, 0), scale(-1, x))))
            y = add(y, scale(-1, v))
            x = mul(x, q)
        values.append(y)
    step = tuple(a % p for a in values[0])
    assert step == tuple(a % p for a in scale(4, s))
    assert all(tuple(a % p for a in v) == tuple((j+1)*a % p for a in step)
               for j, v in enumerate(values))
    w = [add(power(v, p), v) for v in values]
    assert all(a % p == 0 for pair in w for a in pair)
    diff = (0, 0)
    for i, c in enumerate(w):
        diff = add(diff, scale((-1)**(p-i) * comb(p, i), c))
    reduced = tuple(a // p * pow(factorial(p)//p, -1, p) % p for a in diff)
    assert reduced == tuple(a % p for a in power(step, p)) != (0, 0)
    print(f"W=Y^7+Y, all W(V_j)=0 mod 7, D_7 W(V)={reduced} mod 7")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the assertions are checked.")
    assert [rank(p) for p in (7, 11, 13, 17)] == [8, 10, 7, 9]
    check_examples()
    check_difference()
