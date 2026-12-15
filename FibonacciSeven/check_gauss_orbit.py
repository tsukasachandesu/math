"""gauss_orbit.md (1), (2) と第 5 節、orbit_length.md の定数の検算。Python 3.10 以上、標準ライブラリのみ。

係数は Q(√5) で厳密に計算する。一般の次数や共通零点の存在は検証しない。
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import zip_longest


def v5(n):
    assert n
    v = 0
    while n % 5 == 0:
        n //= 5
        v += 1
    return v


@dataclass(frozen=True)
class K:
    """x + y√5"""
    x: Fraction
    y: Fraction = Fraction(0)

    def __add__(self, b):
        return K(self.x + b.x, self.y + b.y)

    def __sub__(self, b):
        return K(self.x - b.x, self.y - b.y)

    def __mul__(self, b):
        return K(self.x*b.x + 5*self.y*b.y, self.x*b.y + self.y*b.x)

    def norm(self):
        return self.x*self.x - 5*self.y*self.y

    def __truediv__(self, b):
        return self * K(b.x, -b.y) * K(Fraction(1, b.norm()))

    def twice_v(self):
        # v(5)=1 なので、体ノルムの 5 進付値は 2v。
        n = self.norm()
        return v5(n.numerator) - v5(n.denominator)


zero, one, root = K(0), K(1), K(0, 1)
t = (root - one) / K(2)
q = zero - t*t


@cache
def power(i):
    if i == 0:
        return one
    return power(i-1)*q if i > 0 else power(i+1)/q


def mul(p, r):
    """多項式の係数は昇べき順。"""
    out = [zero] * (len(p) + len(r) - 1)
    for i, u in enumerate(p):
        for j, v in enumerate(r):
            out[i+j] = out[i+j] + u*v
    return out


def operators(limit):
    p, rows = [one], []
    for a in range(limit+1):
        den = one
        for j in range(a):
            den = den * (power(a) - power(j))
        rows.append([u/den for u in p])
        p = mul(p, [zero - power(a), one])
    return rows


def check_product(E, a):
    """独立な変数 X,Y に対する E_a(XY) の係数を両辺で比較する。"""
    rhs = [[zero]*(a+1) for _ in range(a+1)]
    for i in range(a+1):
        for j, x in enumerate(E[i]):
            for k, y in enumerate(E[a-i]):
                rhs[j][i+k] = rhs[j][i+k] + power(-i*(a-i))*x*y
    for j, row in enumerate(rhs):
        for k, c in enumerate(row):
            assert c == (E[a][j] if j == k else zero)


def check_composition(E, a, b):
    """E_a(X)E_b(X) を最高次から E_j(X) の基底に展開する。"""
    p = mul(E[a], E[b])
    for j in range(a+b, -1, -1):
        c = p[j] / E[j][j]
        assert c == zero or c.twice_v() >= 0
        for i, u in enumerate(E[j]):
            p[i] = p[i] - c*u
    assert p == [zero]*len(p)


def check_y(E, a, s):
    """τ^i y の和を通分し、式 (2) と z^0,…,z^(-4) の係数を調べる。"""
    assert sum(E[a], zero) == zero
    den, num = [one], [zero]
    scale = K(5**s)
    div = power(a) - one
    assert div.twice_v() == 1 + 2*v5(a)
    for j in range(a):
        # τ^i y では j < i のときだけ -5^s z q^j H(q^j z) が現れる。
        c = power(j) * sum(E[a][j+1:], zero)
        assert c == E[a-1][j] / div
        factor = [one, zero - t*power(j)]
        num = [u - v for u, v in zip(mul(num, factor), mul(den, [zero, scale*root*t*c]))]
        den = mul(den, factor)
    assert min(x.twice_v() for x in den if x != zero) == 0
    assert min(x.twice_v() for x in num if x != zero) == 2*(s - v5(a))
    # 全ての極は |z|_5=1 上にある。無限遠での展開は半径 1 の直外でも有効。
    coeff = []
    t_inv = one
    for r in range(5):
        c = num[a-r] if r <= a else zero
        for i in range(1, min(a, r)+1):
            c = c - den[a-i]*coeff[r-i]
        coeff.append(c / den[a])
        eigen = sum((x*power(-(r+1)*j) for j, x in enumerate(E[a-1])), zero)
        assert coeff[r] == scale*root*t_inv*eigen/div
        if r == 0:
            assert eigen == K((-1)**(a-1)) * power(-(a*(a-1)//2))
            assert coeff[0].twice_v() == 2*(s - v5(a))
        t_inv = t_inv / t


def diff(p, r):
    out = [x-y for x, y in zip_longest(p, r, fillvalue=zero)]
    while out and out[-1] == zero:
        out.pop()
    return out


def divide(p, monic):
    assert monic[-1] == one
    out = [zero] * max(0, len(p)-len(monic)+1)
    for i in reversed(range(len(out))):
        if len(p) == i+len(monic):
            out[i] = p[-1]
            p = diff(p, [zero]*i + [p[-1]*x for x in monic])
    assert len(p) < len(monic)
    return out, p


def check_compression(x, y, v):
    """第 5 節。行列 [[a I O, C1], [a B, C2]] の余因子表示を圧縮する。"""
    a = K(5**v)
    I = mul([K(-x), one], [K(-y), one])
    O = [one, zero, one]
    A = mul(I, O)
    B = [K(2), zero, zero, zero, one]
    C1 = [one, zero, zero, zero, one]
    C2 = [K(3), zero, zero, zero, K(2)]
    # D=4。E=det(C)/a は 8 次で、E(1) は単元。
    E = diff(mul(A, C2), mul(B, C1))
    assert len(E) == 9 and sum(E, zero).twice_v() == 0
    rem = divide(E, I)[1]
    r1, r2 = divide(C1, I)[1], divide(C2, I)[1]
    H, rest = divide(diff(rem, diff(mul(A, r2), mul(B, r1))), I)
    assert not rest
    u = diff(mul(O, r2), [zero-h for h in H])
    w = mul(O, r1)
    assert max(len(u), len(w)) <= 4
    # R_* = (u R_1 - w R_2) / a
    col0 = diff(mul(u, A), mul(w, B))
    col1 = [c/a for c in diff(mul(u, C1), mul(w, C2))]
    assert max(len(col0), len(col1)) <= 8
    assert col0 == mul(O, rem) and sum(col0, zero).twice_v() == 0
    assert all(c == zero or c.twice_v() >= 0 for c in col0)
    assert all(c == zero or c.twice_v() >= -2*v for c in col1)


def check_lengths():
    """orbit_length.md 第 4–5 節の端点と二次式の厳密な比較。"""
    f = Fraction
    # s=1/√D, D≥4 で 0<s≤1/2。両行で DH の定数項は 1/20 以下。
    h = f(1, 20)
    a = f(1, 10)
    u = f(1, 4)  # 1/D の最大値
    assert h+a+u/2 == f(275, 1000) < (1-2*a-u)**2 == f(3025, 10000)
    # (D−1)(aδ1+δ1²/2)=(1−u)(1/5+2u) は 0≤u≤1/4 で増加
    assert 2-f(1, 5)-4*u > 0
    assert (1-u)*(f(1, 5)+2*u) == f(525, 1000) < (1-2*a)**2-h
    s = f(1, 2)
    x = f(13, 20)
    assert h+a*x+x*x/2 == f(32625, 100000) < (1-(2*a+x)*s)**2 == f(330625, 1000000)
    x = f(6, 5)
    # A_av=1−4as+(4a²+ax+x²/2)s² の実数全体での最小値
    m = 1-(4*a)**2/(4*(4*a*a+a*x+x*x/2))
    assert h+a*x+x*x/2 == f(89, 100) < m == f(21, 22)
    assert 3*(a/2+a) == f(9, 20)
    assert 4/f(9, 20)**2/25 == f(64, 81) < 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("最適化を無効にして実行してください。")
    check_lengths()
    rows = operators(25)
    for a in range(13):
        check_product(rows, a)
    for a in range(9):
        for b in range(9):
            check_composition(rows, a, b)
    for a in range(1, 26):
        check_y(rows, a, 2)
    for x, y in [(6, 11), (6, 6), (-4, 26)]:
        for v in [0, 1, 5]:
            check_compression(x, y, v)
    print("積の公式 13 例、合成 81 例、E_a y の恒等式と付値 25 例、ローラン係数 125 個、余因子表示の圧縮 9 例、軌道長の定数比較を確認")
