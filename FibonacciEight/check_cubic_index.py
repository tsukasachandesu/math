"""cubic_index.md の局所補正と各区間の階数を整数・有理数演算で検算する。"""
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod

from check_curve import K, pi5, q, r, t


def mul(a, b):
    """z^N で打ち切る。N は両入力の長さ。"""
    out = [0]*len(a)
    nz = [(j, v) for j, v in enumerate(b) if v]
    for i, u in enumerate(a):
        if u:
            for j, v in nz:
                if i+j >= len(a):
                    break
                out[i+j] += u*v
    return out


def mod(x, ell):
    return x.numerator * pow(x.denominator, -1, ell) % ell


def full_rank(rows, ell):
    for i, row in enumerate(rows):
        j = next((j for j, v in enumerate(row) if v % ell), None)
        assert j is not None
        inv = pow(row[j], -1, ell)
        for k in range(i+1, len(rows)):
            if rows[k][j] % ell:
                c = rows[k][j]*inv % ell
                rows[k] = [(x-c*y) % ell for x, y in zip(rows[k], row)]


def products(fib):
    """二重和を幾何級数でまとめた L と、M_i の有理係数を直接照合する。"""
    N = len(fib)-1
    even, odd, target = [[1]+[0]*(N-1) for _ in range(3)]
    for i in (1, 2, 4):
        U, V, L = [0]*N, [0]*N, [K()]*N
        for j in range(1, (N-1)//i+1):
            U[i*j] = F(1, fib[j])
            V[i*j] = F((-1)**j, fib[j])
        for k in range(1, (N-1)//(2*i)+1):
            x = r**k
            L[2*i*k] = pi5*(x*x if k%2 else -x)/(1-x*x)
            assert L[2*i*k] == (x if k%2 else K(-1))/fib[2*k]
            c = 2*L[2*i*k] + U[2*i*k] + V[2*i*k]
            assert c == (2*pi5*x/(1-x) if k%2 else 0)  # (I2)

        def diff(row, j):
            return row[j] - (row[j-4*i] if j >= 4*i else 0)

        M = [2*diff(L, j) + (pi5 if j == 2*i else 0) for j in range(N)]
        assert all(x.b == 0 for x in M)
        u, v = ([diff(row, j) for j in range(N)] for row in (U, V))
        even = mul(even, [y-x for x, y in zip(u, v)])
        odd = mul(odd, [x+y+m.a for x, y, m in zip(u, v, M)])
        target = mul(target, v)
    return even, odd, target


def small(fib, n, d, ell, scale):
    """(I3) の対数係数と 4s 本の列の階数。"""
    Qmax = (3*n+d-1)//d
    inv = pow(fib[d+1], -1, ell)  # t^d ≡ 1/F_{d+1}
    log = [0] + [pow(j, -1, ell) for j in range(1, Qmax)]
    for j in range(1, Qmax):
        x = F(scale, fib[d*j])
        assert mod(x, ell) == mod(F(scale, fib[d]), ell)*pow(inv, j-1, ell)*log[j] % ell
    powers = [[1]+[0]*(Qmax-1)]
    for _ in range(3):
        powers.append(mul(powers[-1], log))
    for b in range(d):
        s, Q = len(range(b, n+1, d)), len(range(b, 3*n, d))
        assert Q <= 4*s and Q < ell
        full_rank([[a[j-h] if j >= h else 0 for h in range(s) for a in powers]
                   for j in range(Q)], ell)


def middle(fib, n, d, ell, scale):
    """§4 の指定列で、行の拡大後の行列式が単元となることを確認。"""
    u = [0]+[F(1, x) for x in fib[1:3*n]]
    v = [0 if j%2 else u[j//2] for j in range(3*n)]
    sq = mul(u, u)
    terms = [[1]+[0]*(3*n-1), u, sq, mul(sq, u), mul(sq, v), mul(mul(v, v), u)]
    cols = [[0]*b + terms[j][:3*n-b] for j, b in (divmod(k, d) for k in range(3*n))]
    rows = [[mod(x*scale**min(3, k//d), ell) for x in row] for k, row in enumerate(zip(*cols))]
    assert all(rows[k][k] for k in range(3*n))
    full_rank(rows, ell)


def large(fib, n, d, ell, scale):
    """(I4) の逆行列を積で照合し、重なる行は (I5)–(I6) の差で検査。"""
    overlap = d%2 == 0 and d < 2*n
    for eps in (0, 1):
        T = [k for k in range(n+1, n+d+1 if overlap else 3*n) if k%2 == eps]
        S = range(len(T))

        def factor(k, indices, other):
            return F(prod(fib[abs(k-a)] for a in other),
                     prod(fib[abs(k-a)] for a in indices if a != k))

        # q<0 なので差の符号には (−1/2)^k と (−2)^u の順序だけが必要。
        left = [(-1)**(k*(len(T)-1)+j)*factor(k, T, S) for j, k in enumerate(T)]
        right = [(-1)**sum(u if u > v else v+1 for v in S if v != u)*factor(u, S, T)
                 for u in S]
        inverse = [[left[j]*right[u]/fib[k-u] for j, k in enumerate(T)] for u in S]
        assert all(x.denominator % ell for row in inverse for x in row)
        for k in T:
            assert all(sum(x / fib[k-u] for u, x in enumerate(col)) == int(k == b)
                       for b, col in zip(T, zip(*inverse)))
        if not overlap:
            continue
        shifts = range(max(0, 3*n-2*d)+eps, n+1, 2)
        pairs = [k for k in T if k+d < 3*n]
        assert len(shifts) >= 2*sum(k < d for k in pairs)
        cols = [(u, 1) for u in shifts] + [(k-d, scale) for k in pairs if k >= d]

        def added(k):
            return [mod(F(c, fib[(k-u)//2]), ell) for u, c in cols]

        representatives = [added(k) for k in T]
        rows = []
        for k in pairs:
            pred = [sum(x / fib[k+d-u] for u, x in enumerate(col)) for col in zip(*inverse)]
            vals = [mod(x, ell) for x in pred]
            # 実際に代表行を消去して全ての残りの行を集める。
            row = [(v-sum(a*b for a, b in zip(vals, col))) % ell
                   for v, col in zip(added(k+d), zip(*representatives))]
            rows.append(row)
            assert row[len(shifts):] == [int(k == b)*mod(F(scale, fib[d]), ell)
                                         for b in pairs if b >= d]
            if k >= d:
                continue
            td = pow(fib[d+1], -1, ell)
            assert vals == [td*int(k == b) for b in T]
            for u, v in zip(shifts, row):
                j = (k-u)//2
                y = F(1, fib[j+d//2]) - F(td, fib[j])
                x = q**j
                rhs = pi5*t**j*(t**(d//2)/(1+x)-t**d/(1-x))
                assert v == mod(y, ell) == mod(rhs.a, ell) and mod(rhs.b, ell) == 0
        full_rank(rows, ell)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    cases = {80: (73, 2161, 2789), 32: (23, 53, 2207, 73, 3571, 2161, 1103, 101, 2521, 1087)}
    for n, primes in cases.items():
        fib = [0, 1]
        for _ in range(3*n-1):
            fib.append(fib[-1]+fib[-2])
        even, odd, target = products(fib)
        # 丸めの章 §8 で用いた二つの積の分母。ここでは倍率を掛ける前に比較。
        den_e, den_o = (lcm(*(x.denominator for x in row)) for row in (even, odd))
        assert gcd(den_e, den_o) == 1
        for ell in primes:
            assert all(ell%i for i in range(2, isqrt(ell)+1))
            d = next(i for i in range(1, 3*n) if fib[i]%ell == 0)
            assert d*d > 16*n and d*ell > 3*n
            scale = ell
            while fib[d] % (scale*ell) == 0:
                scale *= ell
            assert any(x.denominator % ell == 0 for x in target)
            assert all(x.denominator % ell for x in (odd if d%2 else even))
            test = small if 2*d <= n else middle if d <= n else large
            test(fib, n, d, ell, scale)
            print(n, ell, d, test.__name__, "OK")
