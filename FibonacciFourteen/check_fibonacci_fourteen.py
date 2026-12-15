"""Finite exact checks for FibonacciFourteen.md. Python 3.10+, SymPy 1.14.
Run as python3 check_fibonacci_fourteen.py [n e]. For small examples only.
All assertions use integers or rationals. The log columns are for display.
"""
from itertools import product
from fractions import Fraction
from math import comb, gcd, lcm, log2
import sys

from sympy import Matrix, Rational, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form


def equations(n, e, contact=4):
    """Columns are z^i Y^j, j first, 0 <= i <= n. Row denominators cleared."""
    stop = contact * n + 1
    fib = [0, 1]
    for _ in range(2, stop):
        fib.append(fib[-1] + fib[-2])
    f = [0] + [Rational(1, x) for x in fib[1:]]
    power = [[1] + [0] * (stop - 1)]
    for _ in range(e):
        power.append([sum(f[i] * power[-1][t-i] for i in range(1, t+1))
                      for t in range(stop)])
    rows = []
    for t in range(stop):
        row = [p[t-i] if t >= i else 0 for p in power for i in range(n+1)]
        den = lcm(*(int(x.q) for x in row if hasattr(x, 'q')))
        rows.append([int(x * den) for x in row])
    return Matrix(rows)


def bezout(a, b):
    u, v, s, t = 1, 0, 0, 1
    while b:
        q = a // b
        a, b, u, v, s, t = b, a-q*b, s, t, u-q*s, v-q*t
    return a, u, v


def integral_kernel(A):
    """Impose integrality of every pivot in the free coordinates."""
    R, pivots = A.rref()
    free = [j for j in range(A.cols) if j not in pivots]
    r = len(free)
    if not r:
        return zeros(0, A.cols), free, 1
    U = zeros(r, A.cols)
    for i, j in enumerate(free):
        U[i, j] = 1
        for h, p in enumerate(pivots):
            U[i, p] = -R[h, j]
    C = eye(r)
    index = 1
    for j in pivots:
        coeff = C * U[:, j]
        m = lcm(*(int(x.q) for x in coeff))
        if m == 1:
            continue
        a = [int(m*x) % m for x in coeff]
        # Index of the congruence kernel, computed before the row operations.
        index *= m // gcd(m, *a)
        for i in range(1, r):
            if a[i]:
                d, u, v = bezout(a[0], a[i])
                x, y = C[0, :], C[i, :]
                C[0, :] = u*x + v*y
                C[i, :] = -(a[i]//d)*x + (a[0]//d)*y
                a[0], a[i] = d, 0
        C[0, :] = (m // gcd(a[0], m)) * C[0, :]
        C = hermite_normal_form(C.T).T
    M = C * U
    assert all(x.is_Integer for x in M)
    return M, free, index


def exact_lll(M):
    """Row LLL with delta=3/4. Rounding uses rational arithmetic throughout."""
    v = [list(map(int, row)) for row in M.tolist()]
    r = len(v)
    mu = [[Fraction(int(i == j)) for j in range(r)] for i in range(r)]
    d = []
    for i in range(r):
        for j in range(i+1):
            t = Fraction(sum(x*y for x, y in zip(v[i], v[j])))
            t -= sum(mu[i][a]*mu[j][a]*d[a] for a in range(j))
            if i == j:
                d.append(t)
            else:
                mu[i][j] = t / d[j]
    k = 1
    while k < r:
        for j in reversed(range(k)):
            t = round(mu[k][j])
            if t:
                v[k] = [x-t*y for x, y in zip(v[k], v[j])]
                for i in range(j+1):
                    mu[k][i] -= t*mu[j][i]
        h = k-1
        a = mu[k][h]
        b = d[k]+a*a*d[h]
        if 4*b >= 3*d[h]:
            k += 1
            continue
        v[k], v[h] = v[h], v[k]
        mu[k][:h], mu[h][:h] = mu[h][:h], mu[k][:h]
        mu[k][h] = a*d[h]/b
        d[k], d[h] = d[k]*d[h]/b, b
        for i in range(k+1, r):
            old = mu[i][k]
            mu[i][k] = mu[i][h]-a*old
            mu[i][h] = old+mu[k][h]*mu[i][k]
        k = max(1, h)
    return Matrix(v) if r else M


def verify(A, L, free, index):
    """Check equations, index in free coordinates and Gram-Schmidt bounds."""
    r = L.rows
    assert A * L.T == zeros(A.rows, r)
    assert len(A.rref()[1]) + r == A.cols
    assert abs(L[:, free].det(method="domain-ge")) == index
    gram, mu, d = L*L.T, eye(r), []
    for i in range(r):
        for j in range(i):
            mu[i, j] = (gram[i, j] - sum(mu[i, h]*mu[j, h]*d[h]
                                          for h in range(j))) / d[j]
            assert 2*abs(mu[i, j]) <= 1
        d.append(gram[i, i] - sum(mu[i, j]**2*d[j] for j in range(i)))
        assert d[i] > 0
        if i:
            assert d[i-1] <= 2*d[i]
    return gram, d


def check(n, e):
    assert n >= 1 and e >= 1
    A = equations(n, e)
    M, free, index = integral_kernel(A)
    r, N = M.shape
    L = exact_lll(M)
    G, d = verify(A, L, free, index)
    c = [int(sum(L[i, :n+1])) % 5 for i in range(r)]
    k = next((i+1 for i in range(r) if c[i]), None)
    if k is None:
        return n, e, N, r, '-', 'inf', '-', '-'
    h = int(max(map(abs, L[k-1, :])))
    rho2 = d[k-1]
    assert rho2 * G[:k-1, :k-1].det() == G[:k, :k].det()
    assert rho2 <= 2**(r-k)*N*h*h and h*h <= (2**k-1)*rho2
    # Test the lower bound on other admissible vectors, not just row k.
    if r <= 5:
        for a in product((-1, 0, 1), repeat=r):
            if sum(i*j for i, j in zip(a, c)) % 5:
                x = Matrix([a]) * L
                assert rho2 <= 2**(r-k)*N*max(map(abs, x))**2
    lo = max(0, (log2(int(rho2.p))-log2(int(rho2.q))-(r-k)-log2(N))/2)
    return n, e, N, r, k, h, f"{lo:.4f}", f"{log2(h):.4f}"


def dual_checks(n, e):
    """Test the explicit orthogonal projection giving the dual upper bound."""
    A = equations(n, e, 2)
    M, free, index = integral_kernel(A)
    L = exact_lll(M)
    G, d = verify(A, L, free, index)
    r, N = L.shape
    gs = []
    for i in range(r):
        v = L[i, :]
        for j in range(i):
            v = v - (v.dot(gs[j])/d[j])*gs[j]
        gs.append(v)
        assert v.dot(v) == d[i]
    total, seen = 0, 0
    for p, u in ((2, 3), (5, 1)):
        for s, j, a in product(range(2), range(e+1), range(u)):
            total += 1
            m = p**(2-s)
            c = zeros(1, N)
            for i in range(a, n+1, u):
                c[0, j*(n+1)+i] = comb(i//u, s)
            b = L*c.T
            k = next((t for t in range(r) if b[t] % m), None)
            if k is None:
                continue
            seen += 1
            w = zeros(1, N)
            for i in range(k, r):
                t = b[i] - w.dot(L[i, :])
                w += ((t-m*round(t/m))/d[i])*gs[i]
            assert all(x % m == 0 for x in L*(c-w).T)
            assert 4*w.dot(w)*d[k] <= m*m*(2**(r-k)-1)
            assert max(map(abs, w))*sum(map(abs, L[k, :])) >= 1
    return total, seen


if __name__ == '__main__':
    if len(sys.argv) not in (1, 3):
        raise SystemExit("usage: python3 check_fibonacci_fourteen.py [n e]")
    pairs = ([(int(sys.argv[1]), int(sys.argv[2]))] if len(sys.argv) == 3
             else [(n, e) for e in (3, 4, 5) for n in range(1, 7)])
    print("n e N r k H(P_k) log2_lower log2_upper")
    for pair in pairs:
        print(*check(*pair), flush=True)
    if len(sys.argv) == 1:
        tests = [dual_checks(n, e) for n, e in product(range(1, 4), repeat=2)]
        print("dual checks: rows, nonzero", *(sum(a) for a in zip(*tests)))
