"""FibonacciSeven の原点条件に対する小規模な完全検算。Python 3.9 以上。

係数順は (u,v) = (0,0),(0,1),...,(n,e)、単項式は z^u Y^v。
R は係数ベクトルのユークリッド半径。原始性や高さの漸近評価は扱わない。
引数なしで標準例を実行。個別例は python3 check_lattice.py n e p W R
"""
from fractions import Fraction as F
from math import comb, gcd, isqrt, lcm, prod
import sys


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def combine(a, x, b, y):
    return [a*u + b*v for u, v in zip(x, y)]


def constraints(n, e, p, W):
    """[z^k Y^j] P(z,f(z)+Y) の行を整数化する。"""
    fib = [0, 1]
    for _ in range(2, W):
        fib.append(fib[-1] + fib[-2])
    f = [F(0)] + [F(1, fib[k]) for k in range(1, W)]
    powers = [[F(1)] + [F(0)]*(W-1)]
    for _ in range(e):
        g = powers[-1]
        powers.append([sum((f[t]*g[k-t] for t in range(1, k+1)), F(0))
                       for k in range(W)])
    rows = []
    for j in range(p):
        for k in range(W):
            row = [comb(v, j)*powers[v-j][k-u] if v >= j and k >= u else F(0)
                   for u in range(n+1) for v in range(e+1)]
            den = lcm(*(a.denominator for a in row))
            z = [int(a*den) for a in row]
            content = gcd(*z)
            if content:
                rows.append([x//content for x in z])
    return rows


def vanishes(v, n, e, p, W):
    """係数行列を使わず、Y の Horner 法で原点条件を再確認する。"""
    a, b = 0, 1
    f = [F(0)]
    for _ in range(1, W):
        a, b = b, a+b
        f.append(F(1, a))
    acc = [[F(0)]*W for _ in range(p)]
    for r in range(e, -1, -1):
        for j in range(p-1, -1, -1):
            for k in range(W-1, -1, -1):
                value = sum(f[t]*acc[j][k-t] for t in range(1, k+1))
                if j:
                    value += acc[j-1][k]
                elif k <= n:
                    value += v[k*(e+1)+r]
                acc[j][k] = value
    return not any(any(row) for row in acc)


def bezout(a, b):
    """(g,x,y) with g>0, ax+by=g, assuming b != 0."""
    x, y, u, v = 1, 0, 0, 1
    while b:
        q, r = divmod(a, b)
        a, b, x, y, u, v = b, r, u, v, x-q*u, y-q*v
    return (a, x, y) if a > 0 else (-a, -x, -y)


def integer_kernel(rows, N):
    """核の基底と、それを整数全格子の基底に延長する補集合を返す。"""
    basis = [[int(i == j) for j in range(N)] for i in range(N)]
    complement = []
    for row in rows:
        if not basis:
            break
        a = dot(row, basis[0])
        for j in range(1, len(basis)):
            b = dot(row, basis[j])
            if b:
                g, x, y = bezout(a, b)
                # 行列式 1 の変換。行の値 (a,b) が (g,0) になる。
                u, v = basis[0], basis[j]
                basis[0] = combine(x, u, y, v)
                basis[j] = combine(-b//g, u, a//g, v)
                a = g
        if a:
            complement.append(basis.pop(0))
    return basis, complement


def determinant(rows):
    """有理数上の消去で独立に検算する。空行列の行列式は 1。"""
    a = [list(map(F, r)) for r in rows]
    det = F(1)
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return F(0)
        if i != j:
            a[i], a[j] = a[j], a[i]
            det = -det
        det *= a[j][j]
        for k in range(j+1, len(a)):
            if a[k][j]:
                a[k] = combine(1, a[k], -a[k][j]/a[j][j], a[j])
    return det


def naive_index(rows, N, basis):
    """RREF の各有理核ベクトルを個別に整数化したときの部分格子指数。"""
    a = [list(map(F, r)) for r in rows]
    rank, free = 0, []
    for j in range(N):
        i = next((i for i in range(rank, len(a)) if a[i][j]), None)
        if i is None:
            free.append(j)
            continue
        a[i], a[rank] = a[rank], a[i]
        a[rank] = [t/a[rank][j] for t in a[rank]]
        for k in range(len(a)):
            if k != rank and a[k][j]:
                a[k] = combine(1, a[k], -a[k][j], a[rank])
        rank += 1
    assert len(free) == len(basis)
    # 自由変数への射影は単射。素朴な基底の像は対角行列になる。
    volume = abs(determinant([[v[j] for j in free] for v in basis]))
    diagonal = [lcm(*(a[k][j].denominator for k in range(rank))) for j in free]
    index = prod(diagonal)/volume
    assert index.denominator == 1 and index >= 1
    return index.numerator, list(zip(free, diagonal))


def gram_schmidt(basis):
    mu, stars, sq = [], [], []
    for v in basis:
        row = [dot(v, w)/s for w, s in zip(stars, sq)]
        u = list(map(F, v))
        for a, w in zip(row, stars):
            u = combine(1, u, -a, w)
        stars.append(u)
        mu.append(row)
        sq.append(dot(u, u))
        assert sq[-1] > 0
    return mu, sq


def lll(basis):
    """δ=3/4。全ての判定を Fraction で行う。"""
    b = basis[:]
    mu, sq = gram_schmidt(b)
    k = 1
    while k < len(b):
        for j in range(k-1, -1, -1):
            q = round(mu[k][j])
            if q:
                b[k] = combine(1, b[k], -q, b[j])
                mu, sq = gram_schmidt(b)
        if sq[k] >= (F(3, 4) - mu[k][k-1]**2)*sq[k-1]:
            k += 1
        else:
            b[k-1], b[k] = b[k], b[k-1]
            mu, sq = gram_schmidt(b)
            k = max(k-1, 1)
    assert all(abs(x) <= F(1, 2) for row in mu for x in row)
    assert all(sq[k-1] <= 2*sq[k] for k in range(1, len(b)))
    return b, mu, sq


def lattice_ball(b, mu, sq, N, R):
    """直交成分を末尾から決め、半径内の全格子点とその整数座標を返す。"""
    c = [0]*len(b)

    def walk(i, left):
        if i < 0:
            v = tuple(sum(a*w[j] for a, w in zip(c, b)) for j in range(N))
            assert dot(v, v) == R*R - left
            yield v, tuple(c)
            return
        shift = sum((mu[j][i]*c[j] for j in range(i+1, len(c))), F(0))
        a, d = shift.numerator, shift.denominator
        # |d*c_i+a|² ≤ d²*left/sq[i] を丸め誤差なしで判定。
        t = isqrt(int(d*d*left/sq[i]))
        for x in range(-((t+a)//d), (t-a)//d + 1):
            c[i] = x
            yield from walk(i-1, left - (x+shift)**2*sq[i])

    return dict(walk(len(b)-1, F(R*R)))


def direct_ball(rows, N, R):
    """格子基底を使わず、周囲の整数点を全探索する。"""
    v = [0]*N

    def walk(i, left):
        if i == N or left == 0:
            w = tuple(v[:i]) + (0,)*(N-i)
            if all(dot(row, w) == 0 for row in rows):
                yield w
            return
        r = isqrt(left)
        for x in range(-r, r+1):
            v[i] = x
            yield from walk(i+1, left-x*x)

    return set(walk(0, R*R))


def check(n, e, p, W, R):
    if min(n, e, R) < 0 or not (1 <= p <= e+1 and W >= 1):
        raise ValueError("n,e,R >= 0, 1 <= p <= e+1, W >= 1")
    N = (n+1)*(e+1)
    rows = constraints(n, e, p, W)
    b, rest = integer_kernel(rows, N)
    b, mu, sq = lll(b)
    assert all(dot(row, v) == 0 for row in rows for v in b)
    assert all(vanishes(v, n, e, p, W) for v in b)
    assert abs(determinant(b+rest)) == 1
    index, diag = naive_index(rows, N, b)
    L = max((i+1 for i, a in enumerate(sq) if a <= R*R), default=0)
    assert all(dot(v, v) <= (2**len(b)-1)*R*R for v in b[:L])
    full = lattice_ball(b, mu, sq, N, R)
    assert all(not any(c[L:]) for c in full.values())
    short = lattice_ball(b[:L], mu[:L], sq[:L], N, R)
    assert set(full) == set(short) == direct_ball(rows, N, R)
    missed = sum(any(w[j] % a for j, a in diag) for w in full)
    assert index > 1 or not missed
    print(f"{n=} {e=} {p=} {W=} {R=}  dim={len(b)}  prefix={L}"
          f"  nonzero={len(full)-1}  naive_index={index}  missed={missed}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    if len(sys.argv) == 1:
        for case in [(1, 1, 1, 3, 2), (1, 1, 1, 4, 2), (2, 2, 1, 5, 2),
                     (3, 3, 2, 4, 2), (3, 2, 2, 5, 2), (2, 4, 3, 3, 2)]:
            check(*case)
    elif len(sys.argv) == 6:
        check(*map(int, sys.argv[1:]))
    else:
        sys.exit("python3 check_lattice.py [n e p W R]")
