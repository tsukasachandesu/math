"""cubic_mixed.md の極の分離と補間。有限和でも同じ等式になる部分を Q(√5) で検算。"""
from fractions import Fraction as F
from math import comb, gcd
from check_curve import K, pi5, q, t
from check_cubic_rounding import inverse

POWERS = (1, 2, 4)


def times(a, b, length):
    c = [K() for _ in range(length)]
    for j, x in enumerate(a):
        if x != 0:
            for k, y in enumerate(b[:length-j]):
                if y != 0:
                    c[j+k] += x*y
    return c


def finite_product(nodes, length):
    """V_i の極を j=0,...,len(nodes)−1 に切った三関数を直接掛ける。"""
    series = [K(1)]
    for i in POWERS:
        f = [K() for _ in range(length)]
        for j in range(i, length, i):
            f[j] = pi5*sum((x**(j//i) for x in nodes), K())
        series = times(series, f, length)
    return series


def residues(nodes, i, x):
    """α^i=1/x とし、他の二関数の積を基底 1,α,...,α^(i−1) で求める。"""
    row = [K(1)] + [K()]*(i-1)
    for h in POWERS:
        if h == i:
            continue
        order = i//gcd(i, h)
        f = [K() for _ in range(i)]
        for y in nodes:
            # y α^h/(1−y α^h) を有限幾何和で有理化する。
            den = 1-y**order/x**(order*h//i)
            assert den != 0
            for a in range(1, order+1):
                b, c = divmod(a*h, i)
                f[c] += pi5*y**a/x**b/den
        row = times(row, f, 2*i)
        row = [row[j]+row[j+i]/x for j in range(i)]
    return row


def check_lift(n, u, cutoff):
    """g z^u を付けた有限積を、本来の無限級数 U_i,V_i の列で補正する。"""
    nodes = [-t*q**j for j in range(cutoff)]
    N = 3*n
    g = [0]*N
    # 積の展開と一致する 8 個の符号。
    for j in range(8):
        g[4*j+u] = (-1)**j.bit_count()
    direct = times(g, finite_product(nodes, N), N)
    tail = [K() for _ in range(N)]
    reconstructed = [K() for _ in range(N)]
    for i in POWERS:
        fib = [0, 1]
        for _ in range(N//i):
            fib.append(fib[-1]+fib[-2])
        parts = [residues(nodes, i, x) for x in nodes]
        for b in range(i):
            # k=b+iK。α の全根で平均すると i の倍数乗だけが残る。
            coeffs = []
            for x, row in zip(nodes, parts):
                value = K()
                for v in range(u, u+29, 4):
                    j = (b-v) % i
                    value += g[v]*row[j]*x**((b-v-j)//i)
                coeffs.append(pi5*value)
            low = (n-b)//i
            stop = (N-1-b)//i+1
            for parity in (0, 1):
                inv = inverse(fib, low, stop, parity)
                cols = [K() for _ in inv]
                for k, row in inv.items():
                    value = sum((a*x**k for a, x in zip(coeffs, nodes)), K())
                    tail[b+i*k] += value
                    for l, entry in enumerate(row):
                        cols[l] += entry*value
                for l, entry in enumerate(cols):
                    assert b+i*l <= n
                    for k in range(l+1, stop):
                        if k % 2 == parity:
                            reconstructed[b+i*k] += entry/fib[k-l]
    assert direct[n+1:] == tail[n+1:] == reconstructed[n+1:]
    assert any(x != 0 for x in direct[n+1:])
    correction = [direct[j]-reconstructed[j] for j in range(n+1)]
    assert any(x != 0 for x in correction)
    for j, value in enumerate(correction):
        reconstructed[j] += value
    assert reconstructed == direct


def check_constants():
    D, p = 4, 10**8
    m = comb(p//2, 2)
    R = comb(m+12, 3)-10
    H = F(1, 8*256**2*81*D**4*p**3)
    assert F(32*p, R) <= H/2
    L = p*p+105*p
    assert L <= 2*p*p
    step = F(1, 256*9*D**2*p**2)
    assert H+p*step+3*L*p*step**2/2 < F(1, 128*9*D**2*p)
    C = F(2*D, 128*9*D**2*p)
    assert F(1, 3*p)-C > 36*D*C
    assert p*step**2/2 == 4*H
    for s in range(1, 24):
        for l in range(s):
            for j in range(s):
                radius = F(2*j+1, 2)
                assert ((s-radius)**2 + 2*(radius-l)*s - (s-l)**2
                        == radius**2-l**2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    check_constants()
    for case in [(28, 0, 2), (32, 1, 3), (32, 4, 4)]:
        check_lift(*case)
    print("OK: 3 finite pole expansions and lifts, constants and interpolation exponents.")
