"""cubic_rounding.md の二成分補間、分母、(R4), (R10)–(R12) の例を有理数で検算する。"""
from fractions import Fraction as F
from itertools import product
from math import prod

from check_curve import K, pi5, q, r, t


def check_period(p, n):
    """周期 p の各項を直接足し、基底 1,φ の二成分を返す。"""
    a, b = [F(0)]*(3*n), [F(0)]*(3*n)
    for k in range(1, (3*n+1)//2):
        if k % 2:
            continue
        if k % 4 == 2:
            entries = range(4, p+1, 4)
            sign = 1
        else:
            entries = range(2, p+1, 4)
            sign = -1
        x = sign*pi5*sum((r**(i*k) for i in entries), K())/(1-r**(p*k))
        a[2*k], b[2*k] = x.a-x.b, 2*x.b
    assert b == [-int(j % 8 == 4) for j in range(3*n)]
    return a, b


def inverse(fib, n, T, parity):
    """(1−x_k y_u)^{-1} の補間公式を成分ごとに検査する。"""
    rows = [k for k in range(n+1, T) if k % 2 == parity]
    cols = range(len(rows))
    x, y = {k: q**k for k in rows}, {u: q**(-u) for u in cols}
    left = {k: prod(1-x[k]*y[v] for v in cols) /
            prod(x[k]-x[l] for l in rows if l != k) for k in rows}
    right = {u: prod(1-x[l]*y[u] for l in rows) /
             prod(y[u]-y[v] for v in cols if v != u) for u in cols}
    out = {}
    D = prod(fib[1:])**4
    for k in rows:
        row = []
        for u in cols:
            v = left[k]*right[u]/(1-x[k]*y[u])/(pi5*t**(k-u))
            assert v.b == 0 and D % v.a.denominator == 0
            row.append(v.a)
        assert all(sum(row[u]/fib[l-u] for u in cols) == int(k == l) for l in rows)
        out[k] = row
    return out


def check_block(n):
    """全ての単位出力に対して補正列を作り、二成分を独立に再評価する。"""
    N = 3*n
    fib = [0, 1]
    for _ in range(2, 2*N+1):
        fib.append(fib[-1]+fib[-2])
    h0, h1 = check_period(112, n)
    f = [F(0)] + [F(1, j) for j in fib[1:N]]
    g = [u*(-1)**j for j, u in enumerate(f)]
    L = prod(fib[1:N+1])
    den = 4*L**10*prod(fib[2::2])
    inv = {T: {**inverse(fib[:N+1], n, T, 0), **inverse(fib[:N+1], n, T, 1)}
           for T in (N, N-4)}

    def multiply(a, b):
        out = [F(0)]*N
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b[:N-i]):
                    if v:
                        out[i+j] += u*v
        return out

    def interpolate(data):
        plus, minus = [F(0)]*(n+1), [F(0)]*(n+1)
        for j, row in inv[len(data)].items():
            for u, value in enumerate(row):
                plus[u] += value*data[j]/2
                minus[u] += (-1)**(j+u)*value*data[j]/2
        total = [a+b for a, b in zip(multiply(plus, f), multiply(minus, g))]
        const = [data[j]-total[j] for j in range(n+1)]
        assert all(den % x.denominator == 0 for x in plus+minus+const)
        for j, c in enumerate(const):
            total[j] += c
        return total

    for j in range(4, N):
        imag = [F(int(i == j)) for i in range(N)]
        data = [-imag[i]+(imag[i-8] if i >= 8 else 0) for i in range(4, N)]
        correction = interpolate(data)
        assert multiply(h1, correction) == imag
        residual = [-x for x in multiply(h0, correction)]
        assert interpolate(residual) == residual
    for j in range(N):
        data = [F(int(i == j)) for i in range(N)]
        assert interpolate(data) == data
    return 2*N-4


def check_tilt():
    """§3 の格子で、グラフの共体積と有限群の位数を確かめる。"""
    for Q in (10**6, 10**8, 10**10):
        d2 = 1+Q*Q
        q2 = 1+F(Q*Q, 4*d2)
        phase = F(Q*Q, 2*d2)
        tilt = -F(1, 2*d2)
        assert phase.denominator == d2 and (phase-tilt).denominator == 2
        assert q2+tilt**2*d2 == F(5, 4)
        assert (q2+tilt**2*d2)*4 < 50**2 < q2*4*d2/100**2


def check_phases():
    """§3 の一行の例で (R10) の閾値を、二座標の有限集合で (R12) を検算する。"""
    def dist(x):
        return abs(x - round(x))

    # Q v − w + Q z/2 = 0, B = 100, r_0 = 1, λ = 1/Q
    Q, B = 10**6, 100
    lam = F(1, Q)
    assert dist(lam*Q)**2 + dist(lam)**2 <= F(1, 8*B)**2
    assert dist(lam*Q/2) > F(1, 8)  # z = 1 なら必要条件を破る。
    # z = 2 では距離が dist(λ Q) そのものなので Δ 以下。
    assert F(2, B) <= F(1, 8)
    z, v, w = 2, -1, 0
    assert Q*v - w + Q*z//2 == 0 and z*z+v*v+w*w <= B*B

    Q, a = 17, 2
    tau = F(1, 16*a*Q)
    h = (F(1, 3), F(1, 5))
    points = [h, (-h[0], -h[1]+tau), (tau, -tau)]
    assert max(map(dist, h)) > tau
    assert all(min(max(dist(t-c*x) for x, t in zip(h, y)) for c in (-1, 0, 1))
               <= tau for y in points)
    assert 16 < (Q+1)**a
    boxes = {}
    for row in product(range(Q+1), repeat=a):
        label = int(16*(sum(i*x for i, x in zip(row, h)) % 1))
        if label in boxes:
            diff = [i-j for i, j in zip(row, boxes[label])]
            assert any(diff) and max(map(abs, diff)) <= Q
            assert all(dist(sum(i*x for i, x in zip(diff, y))) <= F(1, 8)
                       for y in points)
            return
        boxes[label] = row
    raise AssertionError("no collision")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    total = sum(check_block(n) for n in (4, 8, 12))
    check_tilt()
    check_phases()
    print(f"OK: {total} two-component unit lifts at p=112, n=4,8,12, 3 graph examples and phase tests.")
