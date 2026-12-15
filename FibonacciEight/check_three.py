"""ternary.md の有限検算。F₉ = F₃[ω] で a+bω を a+3b と表す。

多項式は次数の低い方から順に係数を並べ、零多項式は [] とする。
"""
from itertools import product


def add(x, y):
    return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)


def neg(x):
    return add(x, x)


def mul(x, y):
    b, a = divmod(x, 3)
    d, c = divmod(y, 3)
    return (a*c - b*d) % 3 + 3 * ((a*d + b*c) % 3)


def inv(x):
    if not x:
        raise ZeroDivisionError
    return next(y for y in range(1, 9) if mul(x, y) == 1)


OMEGA = 3
Q = neg(OMEGA)
T = add(1, Q)
Z = [0, 1, 0, 1]


def orbit(m):
    z, y = 1, 0
    for _ in range(abs(m)):
        if m < 0:
            z = mul(z, inv(Q))
        x = mul(T, z)
        step = mul(OMEGA, mul(x, inv(add(1, neg(x)))))
        y = add(y, step if m >= 0 else neg(step))
        if m >= 0:
            z = mul(z, Q)
    return z, y


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def plus(p, q):
    out = p + [0] * max(0, len(q) - len(p))
    for i, a in enumerate(q):
        out[i] = add(out[i], a)
    return trim(out)


def times(p, q):
    if not p or not q:
        return []
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] = add(out[i+j], mul(a, b))
    return trim(out)


def comp(p, q):
    out = []
    for a in reversed(p):
        out = plus(times(out, q), [a])
    return out


def gcd(p, q):
    while q:
        while len(p) >= len(q):
            c = neg(mul(p[-1], inv(q[-1])))
            p = plus(p, [0] * (len(p) - len(q)) + times([c], q))
        p, q = q, p
    return times(p, [inv(p[-1])]) if p else []


def split(p):
    """Horner 法の各段で Y³ を Z−Y に置き換える。"""
    a, b, c = [], [], []
    for coefficient in reversed(p):
        a, b, c = plus([coefficient], [0] + c), plus(a, times([2], c)), b
    return a, b, c


def compressed(p):
    a, b, c = split(p)
    return gcd(gcd(a, b), c)


def check():
    assert mul(OMEGA, OMEGA) == 2 and neg(mul(T, T)) == Q
    assert orbit(4) == (1, OMEGA) and orbit(-4) == (1, neg(OMEGA))
    assert all(orbit(m)[0] != 1 for m in (1, 2, 3))
    count = 0
    for coefficients in product(range(3), repeat=8):
        p = trim(list(coefficients))
        a, b, c = split(p)
        restored = plus(comp(a, Z), plus([0] + comp(b, Z), [0, 0] + comp(c, Z)))
        assert p == restored
        direct = gcd(gcd(p, comp(p, [OMEGA, 1])), comp(p, [neg(OMEGA), 1]))
        assert direct == comp(compressed(p), Z)
        count += bool(p)
    assert count == 6560
    p2 = times([0, 1], plus(Z, [1]))
    assert compressed(Z) == [0, 1] and compressed(p2) == [1, 1]
    assert gcd(compressed(Z), compressed(p2)) == [1]
    print(f"OK: T(±4) = ±ω, {count} nonzero polynomials of degree ≤ 7,"
          " zero polynomial, and a two-row example.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    check()
