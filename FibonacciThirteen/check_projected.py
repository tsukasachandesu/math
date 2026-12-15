"""Exact finite checks for projected.md. Python 3.10+, standard library only."""

from fractions import Fraction as Q
from math import comb, factorial, lcm, prod


def fibonacci(n):
    f = [0, 1]
    for _ in range(2, n + 1):
        f.append(f[-1] + f[-2])
    return f


def mul(x, y):
    """Multiplication in Z[t], t^2=1-t."""
    a, b = x
    c, d = y
    return a*c + b*d, a*d + b*c - b*d


def powers(t, n):
    seq = [(1, 0)]
    for _ in range(n):
        seq.append(mul(seq[-1], t))
    return seq


def check_shifts():
    f = fibonacci(64)
    t = powers((0, 1), 64)
    q = powers((-1, 1), 8 * 64)
    count = 0
    for k in range(1, 65):
        factor = mul((f[k], 2*f[k]), t[k])
        a = b = 0
        for j in range(1, 9):
            x, y = q[(j-1)*k]
            a, b = a+x, b+y
            x, y = q[j*k]
            # [z^k] (f(z) - f(q^j z)), multiplied by F_k.
            assert (1-x, -y) == mul(factor, (a, b))
            count += 1
    return count


def mod(x, p):
    return x.numerator * pow(x.denominator, -1, p) % p


def check_periods():
    """Residue expansion of F_u f at several split primes."""
    count = 0
    for p in (11, 19, 29, 31, 41, 59, 61, 71):
        f = fibonacci((p+1)*6)
        u = next(i for i in range(1, p+2) if f[i] % p == 0)
        for t in range(p):
            if (t*t+t-1) % p:
                continue
            q = -t*t % p
            assert next(i for i in range(1, p) if pow(q, i, p) == 1) == u
            for k in range(1, 6*u+1):
                r, rem = divmod(k, u)
                expected = 0 if rem else pow(t, k-u, p)*pow(r, -1, p) % p
                assert mod(Q(f[u], f[k]), p) == expected
                count += 1
    return count


def convolve(x, y, n):
    return [sum(x[j]*y[k-j] for j in range(k+1)) for k in range(n)]


def check_pade():
    count = 0
    for d, h in ((1, 1), (2, 2), (5, 1), (10, 1), (50, 1)):
        length = 5**h
        order = (length+1)*(d+1)-1
        c = []
        for k in range(length+1):
            a = [Q(1)] + [Q(0)]*d
            for i in range(length+1):
                if i == k:
                    continue
                v = [Q((-1)**j * comb(d+j, j), (k-i)**(d+1+j)) for j in range(d+1)]
                a = convolve(a, v, d+1)
            c.append(a[::-1])
        # Taylor coefficients times r! agree with the expansion at infinity.
        for r in range(order+1):
            total = sum(c[k][j]*comb(r, j)*k**(r-j)
                        for k in range(length+1) for j in range(min(r, d)+1))
            assert total == int(r == order)
            count += 1
        scale = factorial(length)**(d+1) * length**d
        for b in range(h):
            for k, row in enumerate(c):
                for j, value in enumerate(row):
                    z = mod(value*scale / (5**(b*j)*factorial(j)), 5)
                    sign = int(k == 0) - int(k == length)
                    assert z == (sign*mod(c[0][0]*scale, 5) if j == 0 else 0) % 5
                    count += 1
            assert mod(c[0][0]*scale, 5) != 0
    return count


def triangular(generators, width, modulus=None):
    """Unimodular row operations on generators, with optional trailing coordinates."""
    rows = [list(v) for v in generators]
    volume = 1
    for i in range(width):
        if modulus:
            # M Z^width lies in the span. Reduce tails before each new pivot.
            rows[i:] = [[x % modulus for x in v] for v in rows[i:]]
            rows.append([modulus*int(k == i) for k in range(width)])
        k = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if k is None:
            return 0, []
        rows[i], rows[k] = rows[k], rows[i]
        for j in range(i+1, len(rows)):
            while rows[j][i]:
                q = rows[j][i] // rows[i][i]
                rows[j] = [x-q*y for x, y in zip(rows[j], rows[i])]
                if rows[j][i]:
                    rows[i], rows[j] = rows[j], rows[i]
        volume *= abs(rows[i][i])
    return volume, [v[width:] for v in rows[width:]]


def jets(w, e, n, b):
    """Integral row scalings fixed for every degree cap s <= n."""
    f = fibonacci(w[0])
    g = [Q(0)] + [Q(5**b, k) for k in f[1:w[0]]]
    gpow = [[Q(1)] + [Q(0)]*(w[0]-1)]
    for _ in range(e):
        gpow.append(convolve(gpow[-1], g, w[0]))
    cols = [[comb(j, i)*gpow[j-i][k-r] if j >= i and k >= r else Q(0)
             for i, width in enumerate(w) for k in range(width)]
            for r in range(n+1) for j in range(e+1)]
    denominator = lcm(*(x.denominator for col in cols for x in col))
    return [[int(x*denominator) for x in col] for col in cols]


def check_indices():
    count = nontrivial = 0
    for w in ((5,), (7,), (7, 2), (8, 3), (8, 3, 1)):
        for e in (2, 3):
            for b in (0, 1):
                n = w[0]+4
                cols = jets(w, e, n, b)
                volumes = {}
                for s in range(n+1):
                    size = (s+1)*(e+1)
                    vectors = [c + [int(i == j) for j in range(size)]
                               for i, c in enumerate(cols[:size])]
                    volume, kernel = triangular(vectors, sum(w))
                    if not volume:
                        continue
                    volumes[s] = volume
                    if s-2 in volumes:
                        assert volumes[s-2]*volume % volumes[s-1]**2 == 0
                    for B in (1, 2, 5):
                        if s-B not in volumes:
                            continue
                        width = B*(e+1)
                        projected = [[sum(v[k::width]) for k in range(width)] for v in kernel]
                        # The scaled image at degree s-B contains M times the
                        # ambient integer lattice for M=its determinant. The
                        # same holds after multiplying the output by z^B-1.
                        index, _ = triangular(projected, width, volumes[s-B])
                        assert index*volume == volumes[s-B]
                        nontrivial += index > 1
                        count += 1
    assert nontrivial > 0
    return count, nontrivial


if __name__ == "__main__":
    print("q-shift coefficients:", check_shifts())
    print("local period coefficients:", check_periods())
    print("logarithmic Pade checks:", check_pade())
    total, nontrivial = check_indices()
    print("index identities:", total, "including", nontrivial, "nontrivial indices")
