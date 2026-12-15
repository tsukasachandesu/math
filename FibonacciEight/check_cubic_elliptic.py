"""cubic_elliptic.md の周期関数を高精度で、二重極の補間を Q(√5) で検算。"""
from decimal import Decimal as Dec, localcontext
from fractions import Fraction as F
from functools import cache

from check_cubic_index import mul
from check_cubic_lift import inverse, sequences
from check_curve import K, pi5, q, t


def functions():
    """移動で解析接続する前の幾何級数表示を各点で独立に和算する。"""
    with localcontext() as ctx:
        ctx.prec = 100
        root = Dec(5).sqrt()
        t0 = (root-1)/2
        q0 = -t0*t0

        @cache
        def f(z):
            # n=0 以外にも大きな項があり得るので、項数を固定して打ち切る。
            return root*sum(x/(1-x) for x in (z*t0*q0**j for j in range(300)))

        def D(z):
            return f(-z)-f(z)+f(-1/z)-f(1/z)

        def L(z):
            return f(z)+f(-z)-f(1/z)-f(-1/z)

        def H(z):
            return L(z*z)-2*L(z)

        def zero(x):
            assert abs(x) < Dec("1e-78"), x

        c = -D(Dec(1))
        assert c > 0
        # ζ²=q の虚点の D(ζ)² を使わずに、(E5) 右辺から d を復元する。
        values = []
        for j in (3, 7, 11, 17, -5, -9, -19, 36, 51):
            z = Dec(j)/13
            zero(D(z)-D(q0*z))
            zero(L(q0*z)-L(z)-2*root)
            zero(H(q0*z)-H(z))
            X, Y, Z, P, Q = D(z)**2, D(z*z), D(z**4), H(z), H(z*z)
            zero(X*Y+c/2*(2*X+Y**2-P**2-c**2))
            zero(Y**2*Z+c/2*(2*Y**2+Z**2-Q**2-c**2))
            zero((X+c*Y)*Q+Y*(Z+c)*P)
            zero(c*c*(P+Q)-2*X*Q+Y*Y*Q-Z*Z*P+P*Q*(P+Q))
            values.append(X-X*(X-c*c)*(Y+c)**2/(c*c*P*P))
        assert values[0] < 0
        for d in values:
            zero(d-values[0])
        return len(values)


def positive(x):
    """a+b√5 の正負を浮動小数点を介さず調べる。"""
    if x.b == 0:
        return x.a > 0
    if x.b < 0:
        return x.a > 0 and x.a*x.a > 5*x.b*x.b
    return x.a >= 0 or 5*x.b*x.b > x.a*x.a


def check_double(n, i, sign):
    s = n//i
    nodes = [sign*t*q**j for j in range(s)]

    def omega(skip=None):
        poly = [K(1)]+[K()]*(n)
        for h, x in enumerate(nodes):
            if h != skip:
                for k in range(n, i-1, -1):
                    poly[k] -= x*poly[k-i]
        return poly

    # B(1/z) は z^-1,…,z^-7 に台を持つ。W の係数を負の次数から順に解く。
    B = {-j: K(F((-1)**j, j)) for j in range(1, 8)}
    om = omega()
    W = {}
    for k in range(-7, 0):
        W[k] = B[k]-sum(om[a]*W[k-a] for a in range(1, min(n, k+7)+1))
    D0 = [-sum(om[k-b]*x for b, x in W.items() if k-b <= n) for k in range(n)]
    A = [K()]*n
    for j, x in enumerate(nodes):
        # z^i=1/x の全ての根で W を表す次数 i 未満の多項式。
        small = [K()]*i
        for k, coeff in W.items():
            d, b = divmod(k, i)
            small[b] += coeff*x**(-d)
        basis = omega(j)
        for b, a in enumerate(small):
            for v in range(n-i+1):
                A[v+b] += pi5*a*basis[v]

        def reduce(poly):
            val = [K()]*i
            for k, a in poly.items():
                d, b = divmod(k, i)
                val[b] += a/x**d
            return val

        # 二重極の主部と一次の係数がともに消える。
        err = dict(B)
        err.update({k: -a for k, a in enumerate(D0)})
        assert reduce(err) == [K()]*i
        der = reduce({k: k*a for k, a in err.items()})
        assert reduce(dict(enumerate(A))) == [-pi5*a/i for a in der]

    # 元のフィボナッチ級数で再計算。余りは小さくても切り捨てない。
    N = 3*n+7
    fib, _ = sequences(N)
    G = [F(0)]*N
    for k in range(1, (N-1)//i+1):
        G[i*k] = F(sign**k, fib[k])
    square = mul(G, G)
    target = [sum(a*square[k-b] for b, a in B.items()) for k in range(3*n)]
    used = [sum(D0[l]*square[k-l]+A[l]*G[k-l] for l in range(min(k+1, n)))
            for k in range(3*n)]
    rem = [target[k]-used[k] for k in range(3*n)]
    assert any(v != 0 for v in rem[n+1:])
    for k in range(n+1, 3*n):
        # (E10) の k/i を切り下げた有限例での上界。定数は検算用。
        bound = 1000*t**(s*s+(2*s+1)*(k//i-s))
        assert positive(bound-rem[k]) and positive(bound+rem[k])
    for eps in (0, 1):
        rows = range(s+eps, 3*s, 2)
        inv = inverse([[F(1, fib[k-v]) for v in range(s)] for k in rows])
        for b in range(i):
            data = [rem[b+i*k] if b+i*k > n else K() for k in rows]
            coeffs = [sum(a*x for a, x in zip(row, data)) for row in inv]
            for k, expected in zip(rows, data):
                assert sum(x/fib[k-v] for v, x in enumerate(coeffs)) == expected
            for v, x in enumerate(coeffs):
                bound = 10000*t**(v*v)
                assert positive(bound-x) and positive(bound+x)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    count = functions()
    cases = [(n, i, sign) for n in (8, 12, 16) for i in (1, 2, 4) for sign in (-1, 1)]
    for case in cases:
        check_double(*case)
    print(f"OK: {count} points at 100-digit precision, {len(cases)} exact double-pole corrections.")
