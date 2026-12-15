"""フィボナッチ数の階乗を使う重みの有限検算。標準ライブラリのみを使う。"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import factorial, lcm, prod

from check_dyson import check_moments, check_order, convolve, dyson, lucas


def valuation5(n):
    assert n > 0
    v = 0
    while n % 5 == 0:
        v += 1
        n //= 5
    return v


def exact_div(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q


def check(e, b, c):
    s = 5**b
    N = 5**(b+c)
    m = 2*N - 1
    L = (e-1)*s
    n = e*m
    order = 2*n + e
    assert e >= 2 and b >= 0 and c >= 1 and L < N
    fib, fact, den, rho = [0, 1], [1, 1], [1, 1], [1, 1]
    for i in range(2, order+1):
        fib.append(fib[-1] + fib[-2])
        fact.append(fact[-1]*fib[i])
        den.append(lcm(den[-1], fib[i]))
        rho.append(exact_div(den[i], den[i-1]))
    H = [exact_div(fact[i], den[i]) for i in range(m+L+1)]
    for k in range(1, m+L+1):
        assert H[k] == prod(rho[u]**(k//u-1) for u in range(1, k+1))

    @lru_cache(None)
    def pade(k):
        a = [(-1)**(j*(j+1)//2) * exact_div(fact[2*k-j], fact[j]*fact[k-j]**2)
             for j in range(k+1)]
        numer = convolve(a, [0]+[exact_div(den[k], fib[j]) for j in range(1, k+1)])
        if k == m:
            assert [j for j in range(N) if a[j] % 5] == [N-1]
            assert sum(numer[:k+1]) % 5 != 0
        return ([-v for v in numer[:k+1]], [u*den[k] for u in a])

    # (8) の前後の指数を別々に求める。
    C0 = Cstar = 1
    for u in range(1, m+1):
        exp0 = sum(max(0, (m-j*s)//u - 1) for j in range(e))
        exp = (e*m+u-1)//u - 2*e if u <= L else exp0
        assert exp >= 0
        C0 *= rho[u]**exp0
        Cstar *= rho[u]**exp
    assert C0 == prod(H[m-j*s] for j in range(e))
    C = Cstar * 5**(e*valuation5(H[m]) - valuation5(Cstar))
    assert isinstance(C, int)
    plus = -m*e*(e-1)*s + Fraction(e*(e-1)*(2*e+1)*s*s, 4)
    minus = e*(e*e-1)*s*s
    h = (minus-plus+1)//2
    poly = dyson(e, s)
    moments = check_moments(poly, e, s)
    orbits = 0
    p = [[0]*(n+1) for _ in range(e+1)]
    for a, coeff in poly.items():
        rep = tuple(sorted(a, reverse=True))
        assert poly[rep] == coeff
        if a != rep:
            continue
        orbits += 1
        stabilizer = prod(factorial(v) for v in Counter(a).values())
        coeff = exact_div(coeff, stabilizer)
        indices = [m+i for i in a]
        assert sum(indices) == n
        assert all(m-j*s <= k <= m+L for j, k in enumerate(indices))
        mult = exact_div(prod(H[k] for k in indices), C)
        assert (mult % 5 == 0) == any(a)
        A = sum(i*i for i in a)
        assert A % 2 == 0
        rows = [[coeff * mult * lucas(h-3*A//2)]]
        for k in indices:
            tmp = [[0]*(len(rows[0])+k) for _ in range(len(rows)+1)]
            for j, row in enumerate(rows):
                for u, block in enumerate(pade(k)):
                    for i, val in enumerate(convolve(row, block)):
                        tmp[j+u][i] += val
            rows = tmp
        assert len(rows) == e+1 and len(rows[0]) == n+1
        for j, row in enumerate(rows):
            for i, val in enumerate(row):
                p[j][i] += val
    assert sum(p[0]) % 5 != 0
    check_order(p, fib, den, order)
    print(f"e={e} s={s} m={m} orbits={orbits} moments={moments} "
          f"P(1,0)%5={sum(p[0]) % 5} order={order}")


def check_limit():
    def atan_sum(p, n):
        return sum(Fraction((-1)**j, (2*j+1)*p**(2*j+1)) for j in range(n))

    lo = 16*atan_sum(5, 12) - 4*atan_sum(239, 7)
    hi = 16*atan_sum(5, 13) - 4*atan_sum(239, 6)
    kl, kh = 3/hi**2, 3/lo**2
    x = Fraction(287776, 10**6)
    assert Fraction(1, 4) < x < Fraction(1, 3)

    def bound(k, pi):
        # B は κ と π を独立に動かしたとき各変数について増加する。
        a = x-x*x+(1-x)**3/(27*x)-(1-x+x*x/3)*(pi*pi/6-Fraction(49, 36))
        assert 1-x+x*x/3-a > 0
        return 1+k-k*x+(Fraction(7, 12)+k/3)*x*x-k*a

    assert Fraction(1260581951289, 10**12) < bound(kl, lo)
    assert bound(kh, hi) < Fraction(1260581951290, 10**12)
    print("1.260581951289 < B(0.287776) < 1.260581951290")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("検算には -O を外して実行してください。")
    for case in [(2, 0, 1), (3, 0, 1), (4, 0, 1), (5, 0, 1),
                 (2, 1, 1), (3, 1, 1)]:
        check(*case)
    check_limit()
