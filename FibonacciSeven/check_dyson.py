"""ダイソンの積と対角パデ近似による構成の有限検算。

Python 3.10 以上、標準ライブラリのみ。通常のモードで実行する。
各例の係数・合同式・消滅次数は整数演算で調べる。
高さと極限値の表示だけに浮動小数点数を使う。有限検算は極限の証明を兼ねない。
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import factorial, lcm, log, prod, sqrt


@lru_cache(None)
def lucas(k):
    """Tr(φ^k)。負の整数にも対応する。"""
    x, y = 2, 1
    for _ in range(abs(k)):
        x, y = y, x + y
    return -x if k < 0 and k % 2 else x


@lru_cache(None)
def q_power(k):
    """q^k を基底 1, φ で表した整数対を返す。q=φ−2, q^(-1)=−1−φ。"""
    x, y = 1, 0
    for _ in range(abs(k)):
        x, y = (-2*x + y, x - y) if k >= 0 else (-x - y, -x - 2*y)
    return x, y


def dyson(e, s):
    """正規化した各辺の因子は ∏_{h<s} (q^h + q^(-h) − X − X^(-1))。"""
    edge = {0: 1}
    for h in range(s):
        tmp = defaultdict(int)
        for v, c in edge.items():
            tmp[v] += (-1)**h * lucas(2*h) * c
            tmp[v-1] -= c
            tmp[v+1] -= c
        edge = tmp
    assert edge[-s] == edge[s] == (-1)**s
    poly = {(0,)*e: 1}
    for i, j in combinations(range(e), 2):
        tmp = defaultdict(int)
        for a, c in poly.items():
            for v, d in edge.items():
                b = list(a)
                b[i] += v
                b[j] -= v
                tmp[tuple(b)] += c*d
        poly = {a: c for a, c in tmp.items() if c}
    return poly


def check_moments(poly, e, s):
    """衝突する添字の総和を 1,φ の両成分で検査し、境界の非零例も調べる。"""
    L = (e-1)*s
    tests = {(0,)*e, tuple(range(0, L+1, s))}
    # 対称性と全成分の平行移動を使い、小さな範囲では全ての型を検査する。
    for tail in combinations_with_replacement(range(min(L, 4)+1), e-1):
        tests.add((0,) + tail)
    for delta in (s-1, s):
        tests.add(tuple(i*delta for i in range(e)))
    for u in sorted(tests):
        x = y = 0
        for a, c in poly.items():
            r, t = q_power(sum(i*j for i, j in zip(a, u)))
            x += c*r
            y += c*t
        collision = any(j-i < s for i, j in zip(u, u[1:]))
        assert ((x, y) == (0, 0)) == collision
    return len(tests)


def convolve(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i+j] += u*v
    return out


def check_order(p, fib, den, order):
    """展開済みの P に f を代入し、ホーナー法で z^order まで調べる。"""
    D = den[order]
    # y を一度掛けるたびに分母を D 倍する。各除算の余りは必ず零。
    coeff = p[-1]+[0]*(order+1-len(p[-1]))
    scale = 1
    for row in reversed(p[:-1]):
        scale *= D
        scaled = [x*D for x in coeff]
        coeff = [sum(scaled[i-j]//fib[j] for j in range(1, i+1))
                 for i in range(order+1)]
        for i, x in enumerate(row):
            coeff[i] += scale*x
    assert not any(coeff[:order])
    assert coeff[order] != 0


def check(e, s, m):
    """次数 e、間隔 s、中心 m の一例を検算する。"""
    assert e >= 2 and s >= 1 and 3*(e-1)*s <= 2*m
    n = e*m
    T = 2*n + e
    fib, fact, den = [0, 1], [1, 1], [1, 1]
    for i in range(2, T+1):
        fib.append(fib[-1] + fib[-2])
        fact.append(fact[-1] * fib[i])
        den.append(lcm(den[-1], fib[i]))

    @lru_cache(None)
    def pade(k):
        # D_k U_k の Y^0 と Y^1 の係数を、z の昇べき順に返す。
        a = []
        for j in range(k+1):
            c, rem = divmod(fact[2*k-j], fact[j]*fact[k-j]**2)
            assert rem == 0
            a.append((-1)**(j*(j+1)//2)*c)
        b = convolve(a, [0]+[den[k]//fib[j] for j in range(1, k+1)])
        return ([-v for v in b[:k+1]], [v*den[k] for v in a])

    poly = dyson(e, s)
    moments = check_moments(poly, e, s)
    const = poly[(0,)*e]
    assert const % factorial(e) == 0
    ct1 = factorial(e*s) // (factorial(s)**e * factorial(e))
    assert (const // factorial(e)) % 5 == ct1 % 5 != 0

    # 両実埋め込みの上界の差の半分を、最も近い整数に丸める。
    plus = -m*e*(e-1)*s + Fraction(e*(e-1)*(2*e+1)*s*s, 4)
    minus = Fraction(2*e*(e*e-1)*s*s, 3)
    h = (minus-plus+1)//2
    D = prod(den[m+i*s] for i in range(e))
    p = [[0]*(n+1) for _ in range(e+1)]
    orbits = 0
    for a, c in poly.items():
        assert sum(a) == 0
        rep = tuple(sorted(a, reverse=True))
        assert poly[rep] == c
        if a != rep:
            continue
        orbits += 1
        # e! で割った和の中で同じ積の係数をまとめる。
        stabilizer = prod(factorial(v) for v in Counter(a).values())
        c, rem = divmod(c, stabilizer)
        assert rem == 0
        indices = [m+i for i in a]
        assert all(0 < k <= m+(e-1-i)*s for i, k in enumerate(indices))
        mult, rem = divmod(D, prod(den[k] for k in indices))
        assert rem == 0
        assert (mult % 5 == 0) == any(a)
        # トレースを先に計算してから、各パデ近似の積を取る。
        weight = c*mult*lucas(h-sum(i*i for i in a))
        rows = [[weight]]
        for k in indices:
            tmp = [[0]*(len(rows[0])+k) for _ in range(len(rows)+1)]
            for j, row in enumerate(rows):
                for u, block in enumerate(pade(k)):
                    for i, x in enumerate(convolve(row, block)):
                        tmp[j+u][i] += x
            rows = tmp
        assert len(rows) == e+1 and len(rows[0]) == n+1
        for j, row in enumerate(rows):
            for i, x in enumerate(row):
                p[j][i] += x
    val = sum(p[0]) % 5
    assert val != 0
    assert p[e][0] != 0
    check_order(p, fib, den, T)
    H = max(abs(x) for row in p for x in row)
    scaled_height = e*log(H)/log((1+sqrt(5))/2)/n**2
    print(f"e={e} s={s} m={m} h={h} orbits={orbits} moments={moments} "
          f"P(1,0)%5={val} order={T} e*log_phi(H)/n^2={scaled_height:.7f}")


def check_limit():
    # マチンの公式と arctan の交代級数の偶数項・奇数項打ち切り。
    def atan_sum(p, n):
        return sum(Fraction((-1)**j, (2*j+1)*p**(2*j+1)) for j in range(n))

    pi_lower = 16*atan_sum(5, 6) - 4*atan_sum(239, 3)
    kappa_upper = 3/pi_lower**2
    # κ<1/2 の範囲で B_* は κ について単調増加。
    quad = Fraction(7, 12) + kappa_upper/3
    upper = 1+kappa_upper-(Fraction(1, 2)-kappa_upper)**2/(4*quad)
    assert upper < Fraction(1289931, 1000000)
    print(f"B_* の有理数上界の近似値 {float(upper):.10f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("検算には -O を外して実行してください。")
    for case in [(2, 1, 5), (2, 5, 25), (3, 5, 25), (4, 1, 5), (5, 1, 25)]:
        check(*case)
    check_limit()
