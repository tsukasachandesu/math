"""cubic_volume.md (V1) の整数指数と実行列式を分けて検算する。

check_curve.py の K=Q(√5) を使う。出力の対数だけ浮動小数点で近似し、
階数、指数、共体積の比の二乗は整数・有理数で計算する。
"""
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, log, sqrt

from check_curve import K, pi5, r


def matrix(p, n, m=None):
    """純三乗なら m=None。簡略化した混合例では V₁V₂V₄ の z 次数を m に制限する。"""
    d = 3*n
    fib = [0, 1]
    for _ in range(d):
        fib.append(fib[-1]+fib[-2])
    # 変数の順は純三乗が U,V、混合例が U₁,U₂,U₄,V₁,V₂,V₄、その後に Y。
    exps = (1,) if m is None else (1, 2, 4)
    bases = [{i*j: K(Fraction(sign**j, fib[j])) for j in range(1, (d-1)//i+1)}
             for sign in (1, -1) for i in exps]
    for a, b in combinations(range(2, p+1, 2), 2):
        h = {}
        for k in range(2, (d+1)//2, 2):
            if (k-a) % p == 0 or (k-b) % p == 0:
                x = r**(k*b) if (k-a) % p == 0 else -r**(k*a)
                h[2*k] = pi5*x/(1-r**(p*k))
        bases.append(h)

    def products(tup, col):
        yield tup, col
        if len(tup) == 3:
            return
        for i in range(tup[-1] if tup else 0, len(bases)):
            nxt = {}
            for u, x in col.items():
                for v, y in bases[i].items():
                    if u+v < d:
                        nxt[u+v] = nxt.get(u+v, K()) + x*y
            yield from products(tup+(i,), nxt)

    normal, target = [], []
    for tup, col in products((), {0: K(1)}):
        if m is None:
            take = tup in ((0, 0, 0), (1, 1, 1))
        else:
            take = tup == (3, 4, 5)
            if len(tup) == 3 and 3 <= tup[0] and tup[-1] <= 5 and not take:
                continue
        for k in range((m if take and m is not None else n)+1):
            v = [K()]*d
            for j, x in col.items():
                if j+k < d:
                    v[j+k] = x
            if take or any(x != 0 for x in v):  # 射影外の零列は省いてよい。
                (target if take else normal).append([x.a for x in v]+[x.b for x in v])
    assert len(target) == (2*(n+1) if m is None else m+1)
    rows = []
    for row in zip(*(normal+target)):
        if any(row):
            den = lcm(*(x.denominator for x in row))
            rows.append([x.numerator*(den//x.denominator) for x in row])
    return rows, len(normal)


def diagonalize(rows, width):
    """最初の width 列で行基本変形し、各行に専用の対角成分を作る。"""
    a = [row[:] for row in rows]
    diag = []
    for j in range(width):
        i = len(diag)
        s = next((l for l in range(i, len(a)) if a[l][j]), None)
        if s is None:
            continue
        a[i], a[s] = a[s], a[i]
        x = a[i]
        diag.append(j)
        for k, y in enumerate(a):
            if k == i or not y[j]:
                continue
            h = gcd(x[j], y[j])
            u, v = x[j]//h, y[j]//h
            z = [u*b-v*c for b, c in zip(y, x)]
            g = gcd(*z)
            a[k] = [w//g for w in z] if g else z
        if len(diag) == len(a):
            break
    assert len(diag) == len(a)  # 今回の例は零行を除くだけで独立。
    return a, [abs(y[j]) for y, j in zip(a, diag)]


def index(rows, diag):
    """列の整数格子の指数。未処理行の対角列を使い、成分の膨張を抑える。"""
    cols = [list(col) for col in zip(*rows)]
    det = 1
    for i, d in enumerate(diag):
        # 対角列 d e_i は元の列の符号違いまで一致する。
        # 各対角列のコピーを用意し、未処理のコピーを使って剰余を取る。
        pivot = [0]*i + [d] + [0]*(len(diag)-i-1)
        for j, c in enumerate(cols):
            while c[i]:
                if abs(c[i]) < abs(pivot[i]):
                    c, pivot = pivot, c
                q = c[i]//pivot[i]
                c[i] -= q*pivot[i]
                for k in range(i+1, len(diag)):
                    if pivot[k]:
                        c[k] = (c[k]-q*pivot[k]) % diag[k]
            cols[j] = c
        det *= abs(pivot[i])
    return det


def gram_det(rows):
    """行グラム行列の行列式。正定値なので Bareiss 法で交換は不要。"""
    a = [[sum(x*y for x, y in zip(row, col) if x and y)
          for col in rows[:i+1]] for i, row in enumerate(rows)]
    prev = 1
    for j, pivot in enumerate(a):
        assert pivot[j] > 0
        for i in range(j+1, len(a)):
            for k in range(j+1, i+1):
                a[i][k] = (pivot[j]*a[i][k]-a[i][j]*a[k][j])//prev
        prev = pivot[j]
    return prev


def split(rows, width):
    a, diag = diagonalize(rows, width)
    g0, g = index([x[:width] for x in a], diag), index(a, diag)
    assert g0 % g == 0
    # (V4)。同時の行変形の前後で比は不変。変形前の整数でグラム行列を作る。
    real_sq = Fraction(gram_det(rows), gram_det([x[:width] for x in rows]))
    assert real_sq >= 1
    return g0//g, real_sq


def check(p, n, m):
    a, width = matrix(p, n, m)
    count = len(a[0])-width
    ind, sq = split(a, width)
    assert ind == 1
    if m is None:
        assert sq > 10**4
    else:
        assert 1 < sq < Fraction(11, 10)
    # log_φ((det Λ/det Λ₀)^(1/a))/n² の表示用。
    val = log(sq.numerator)-log(sq.denominator)+2*log(ind)
    print(p, n, m, len(a), count, ind, f"{val/(2*count*n*n*log((1+sqrt(5))/2)):.9f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    # 原始的な核の基底は (−3,−2,6)。射影指数は 6、共体積は 7。
    assert split([[2, 0, 1], [0, 3, 1]], 2) == (6, Fraction(49, 36))
    print("p n m rank a index normalized_log_volume")
    for p in (4, 8):
        for n in (3, 4, 5, 6):
            for m in (None, 0, 1):
                check(p, n, m)
