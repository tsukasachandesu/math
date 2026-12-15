"""商格子の共体積と対称な q 軌道多項式の有限検算。標準ライブラリのみ。"""

from math import comb

from check_projected import jets, mul, powers, triangular


def gram_det(rows):
    """独立な整数行のグラム行列式。Bareiss 法で各除算の整除も確かめる。"""
    if not rows:
        return 1
    g = [[sum(x*y for x, y in zip(u, v)) for u in rows] for v in rows]
    prev = 1
    for k in range(len(g)-1):
        pivot = g[k][k]
        assert pivot > 0
        for i in range(k+1, len(g)):
            for j in range(k+1, len(g)):
                g[i][j], rem = divmod(pivot*g[i][j] - g[i][k]*g[k][j], prev)
                assert not rem
        prev = pivot
    return g[-1][-1]


def check_heights():
    count = strict = 0
    for w in ((5,), (7,), (7, 2), (8, 3), (8, 3, 1)):
        for e in (2, 3):
            for b in (0, 1):
                n = w[0] + 1
                cols = jets(w, e, n, b)
                heights, grams = [], []
                for s in range(n+1):
                    size = (s+1)*(e+1)
                    tagged = [c + [int(i == j) for j in range(size)]
                              for i, c in enumerate(cols[:size])]
                    # ユニモジュラ変形で得た整数核の基底を直接使う。
                    vol, basis = triangular(tagged, sum(w))
                    if not vol:
                        continue
                    heights.append(gram_det(basis))
                    grams.append(gram_det(list(zip(*cols[:size]))))
                    assert grams[-1] == heights[-1] * vol**2
                    if len(heights) >= 3:
                        assert grams[-2]**2 >= grams[-3]*grams[-1]
                        assert heights[-2]**2 >= heights[-3]*heights[-1]
                        strict += heights[-2]**2 > heights[-3]*heights[-1]
                        count += 1
    assert strict > 0
    return count, strict


def check_orbits(limit=32):
    # check_projected.mul は基底 (1,t), t^2=1-t を使う。q=t-1。
    pos, neg = powers((-1, 1), limit), powers((-2, -1), limit)
    poly = [(-1, 0), (1, 0)]
    for m in range(limit+1):
        if m:
            assert mul(pos[m], neg[m]) == (1, 0)
            for root in (pos[m], neg[m]):
                products = [mul(root, c) for c in poly] + [(0, 0)]
                poly = [(a-x, b-y) for (a, b), (x, y)
                        in zip([(0, 0)] + poly, products)]
        degree = 2*m + 1
        assert len(poly) == degree + 1 and poly[-1] == (1, 0)
        for i, (a, b) in enumerate(poly):
            assert b == 0
            assert (a - (-1)**(degree-i) * comb(degree, i)) % 5 == 0
    return limit + 1


if __name__ == "__main__":
    total, strict = check_heights()
    print(f"共体積の対数凹性 {total} 件（狭義 {strict} 件）")
    print(f"対称な軌道多項式の整数性と法 5 の還元 {check_orbits()} 件")
