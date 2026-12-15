"""Finite checks for (87), (88) and example.md. Python 3.10+, standard library.
Run without -O so that the assertions are active.
"""
from fractions import Fraction as Q
from math import comb, lcm


def independent_columns(matrix):
    """Greedy column basis over F_5. The input has full row rank."""
    a = [row[:] for row in matrix]
    pivots = []
    for j in range(len(a[0])):
        k = len(pivots)
        i = next((i for i in range(k, len(a)) if a[i][j] % 5), None)
        if i is None:
            continue
        pivots.append(j)
        a[i], a[k] = a[k], a[i]
        inv = pow(a[k][j], -1, 5)
        a[k] = [(v * inv) % 5 for v in a[k]]
        for h in range(k + 1, len(a)):
            a[h] = [(u - a[h][j] * v) % 5 for u, v in zip(a[h], a[k])]
    assert len(pivots) == len(a)
    return pivots


def block(p, R, K):
    m = min(p - 1, K)
    return independent_columns([
        [comb(K - a, ell) % 5 for a in range(m + 1)]
        for ell in range(max(0, K - R + 1), m + 1)
    ])


def solve(a, rhs):
    """Rational square system with a single right-hand side."""
    rows = [list(map(Q, row + [b])) for row, b in zip(a, rhs)]
    n = len(rows)
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        t = rows[j][j]
        rows[j] = [v / t for v in rows[j]]
        for i in range(j + 1, n):
            t = rows[i][j]
            if t:
                rows[i] = [x - t*y for x, y in zip(rows[i], rows[j])]
    ans = [Q(0)] * n
    for i in reversed(range(n)):
        ans[i] = rows[i][-1] - sum(rows[i][j]*ans[j] for j in range(i+1, n))
    return ans


def check_contact(r, p, R):
    L = 5**r
    W = R * L
    cols = [(j + L*a, K - a) for j in range(L) for K in range(R+p-1)
            for a in block(p, R, K)]
    assert len(set(cols)) == p*W
    fib = [0, 1]
    for _ in range(2, W):
        fib.append(fib[-1] + fib[-2])
    f = [Q(0)] + [Q(1, v) for v in fib[1:]]
    powers = [[Q(1)] + [Q(0)] * (W-1)]
    for _ in range(R+p-2):
        powers.append([sum((f[j] * powers[-1][k-j] for j in range(1, k+1)),
                           Q(0)) for k in range(W)])
    # Use the original Y variable and absorb the scalar 5^(r*j) in each column.
    rows = [[comb(j, h)*powers[j-h][k-i] if i <= k and h <= j else 0
             for i, j in cols] for h in range(p) for k in range(W)]
    rhs = [int(h == 0 and k == p*L) for h in range(p) for k in range(W)]
    coeff = solve(rows, rhs)
    assert all(sum(u*v for u, v in zip(row, coeff)) == b for row, b in zip(rows, rhs))
    for b in range(r):
        corrected = [v / 5**(b*j) for v, (_, j) in zip(coeff, cols)]
        den = lcm(*(v.denominator for v in corrected))
        assert den % 5 and all(int(v*den) % 5 == 0 for v in corrected)
    # Multiplication by z^(pL) in the jet coordinates at z=1 is invertible.
    for k in range(1, 10):
        independent_columns([[comb(p*L+i, h) for i in range(k)] for h in range(k)])


def check_example(e, s, bmax):
    """Integral normal form of T_b(A), T_b(B) and their monomial multiples."""
    d = (e+1)//2
    v = e+1-d
    c = 5**(bmax*d+1)
    for b in range(bmax+1):
        def normal(i, j):
            l, u = divmod(i, s)
            h, w = divmod(j+l*d, e+1)
            return (u, w, 5**(l*(d*(bmax-b)+1)+b*h*(e+1)))
        for i in range(3*s):
            for j in range(2*e+1):
                u, w, t = normal(i+s, j)
                m, n, a = normal(i, j+d)
                assert (u,w,t*5**(b*d)) == (m,n,c*a)
                u, w, t = normal(i+s, j+v)
                m, n, a = normal(i, j)
                assert (u,w,t) == (m,n,c*5**(b*v)*a)
                if i >= s and j <= e:
                    assert a % 5 == 0


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O")
    count = 0
    for p in range(1, 19):
        for R in range(2, 25):
            assert sum(len(block(p, R, K)) for K in range(R+p-1)) == R*p
            count += R+p-1
    print("binomial blocks:", count)
    cases = [(1, 1, 5), (1, 2, 3), (1, 3, 3), (1, 6, 2), (2, 1, 2)]
    for case in cases:
        check_contact(*case)
    print("exact Fibonacci systems:", len(cases))
    for e in range(2, 15):
        for s in range(1, 6):
            check_example(e, s, 4)
    print("ideal reduction cases (e, s, b):", 13*5*5)
