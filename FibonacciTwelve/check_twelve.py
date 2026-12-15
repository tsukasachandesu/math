"""第12稿の §2 の有限部分と §7 の (43) の判定法を整数・有理数だけで検算する。"""

from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, inf, lcm


def certificate(n):
    """(22) の消滅・整性・法2の係数を調べ、(23) の分母のビット長を返す。"""
    if n < 6:
        raise ValueError("法2の計算には n >= 6 が必要")
    fib = [0, 1]
    for _ in range(2, 2 * n + 1):
        fib.append(fib[-2] + fib[-1])
    factorial = [1]
    for f in fib[1:]:
        factorial.append(factorial[-1] * f)

    q = []
    for k in range(n + 1):
        c, remainder = divmod(factorial[2 * n - k], factorial[n - k] ** 2 * factorial[k])
        assert remainder == 0
        q.append((-1) ** (k * (k + 1) // 2) * c)

    qf = [
        sum((Fraction(q[k], fib[a - k]) for k in range(min(a, n + 1))), Fraction(0))
        for a in range(2 * n + 1)
    ]
    assert not any(qf[n + 1:])
    scale = Fraction(lcm(*fib[1:n + 1]), 2)
    x = [-scale * c for c in qf[:n + 1]] + [scale * c for c in q]
    assert all(c.denominator == 1 for c in x)
    x = [c.numerator for c in x]
    odd = {n, n - 1} if n % 3 == 1 else {n}
    assert {i for i, c in enumerate(x) if c % 2} == odd

    g = gcd(*x)
    primitive = [c // g for c in x]
    assert sum(primitive[n % 3:n + 1:3]) % 2 == 1
    return sum(map(abs, primitive)).bit_length()


def v5(x):
    """0 の付値は +∞ とする。"""
    if not x:
        return inf
    num, den = x.numerator, x.denominator
    v = 0
    while num % 5 == 0:
        num //= 5
        v += 1
    while den % 5 == 0:
        den //= 5
        v -= 1
    return v


def unit_column(rows, low):
    """(43) の (ν, ν_L == ν) を返す。low は 0 始まりの列番号の集合。"""
    c = [list(map(Fraction, row)) for row in rows]
    if not c or not c[0] or any(len(row) != len(c[0]) for row in c):
        raise ValueError("空でない長方形行列が必要")
    low = set(low)
    if not low.issubset(range(len(c[0]))):
        raise ValueError("列番号が範囲外")
    nu = 0
    pivots = []
    for i, row in enumerate(c):
        j = min(range(len(row)), key=lambda k: v5(row[k]))
        pivot = row[j]
        if not pivot:
            raise ValueError("行は一次独立でなければならない")
        pivots.append(j)
        nu += v5(pivot)
        c[i] = [x / pivot for x in row]
        for h, other in enumerate(c):
            if h != i and other[j]:
                c[h] = [x - other[j] * y for x, y in zip(other, c[i])]
    assert all(v5(x) >= 0 for row in c for x in row)
    assert all(row[j] == (i == k) for i, row in enumerate(c) for k, j in enumerate(pivots))
    return nu, any(v5(row[j]) == 0 for row in c for j in low)


def by_minors(rows, low):
    """小さい例の参照値を全列挙で求める。行が従属なら None。"""
    def det(i, cols):
        if not cols:
            return 1
        return sum((-1)**k * rows[i][j] * det(i + 1, cols[:k] + cols[k + 1:])
                   for k, j in enumerate(cols))

    nu = nu_low = inf
    for cols in combinations(range(len(rows[0])), len(rows)):
        v = v5(det(0, cols))
        nu = min(nu, v)
        if low.intersection(cols):
            nu_low = min(nu_low, v)
    return None if nu == inf else (nu, nu == nu_low)


def check_pivots():
    count = 0
    for entries in product((0, 1, 5), repeat=6):
        rows = [entries[:3], entries[3:]]
        low = {0}
        expected = by_minors(rows, low)
        if expected is not None:
            assert unit_column(rows, low) == expected
            count += 1

    # b=e=1, B=25。P = (z-1)^B Y + a は 5 T_b P(1+X,y) = X^B y + 5a。
    # a=0,1 の二行を合わせると、飽和後には定数列に単元が出る。
    B = 25
    z_coeffs = [comb(B, i) * (-1)**(B - i) for i in range(B + 1)]
    translated = [sum(comb(i, k) * z_coeffs[i] for i in range(k, B + 1))
                  for k in range(B + 1)]
    assert translated == [0] * B + [1]
    rows = [[5 * a] + [0] * B + translated for a in (0, 1)]
    low = {j * (B + 1) + k for j in (0, 1) for k in range(B)}
    assert unit_column(rows[1:], low) == by_minors(rows[1:], low) == (0, False)
    assert unit_column(rows, low) == by_minors(rows, low) == (1, True)
    return count + 2


def main():
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください")
    expected = (180, 206, 233, 266, 295, 333, 363, 400, 437, 483, 520)
    for n, bits in enumerate(expected, 14):
        b = certificate(n)
        assert b == bits and 16 * (n + 1)**3 * 2**b < 2**(n * n)
        print(f"n={n}  b={b}")
    assert (576 * 26**3)**80 < 2**1875
    print("§2 の表と n=25 の初期不等式を確認")
    print(f"(43) のピボット法と小行列式の全列挙が {check_pivots()} 例で一致")


if __name__ == "__main__":
    main()
