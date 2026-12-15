"""residue_pairs.md の検算。原点条件の有理解を作る。漸近的な高さの保証は含まない。"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb, lcm, prod

from check_dyson import convolve
from check_gauss_orbit import K, one, power, root, t, zero


def fibonacci(limit):
    fib = [0, 1]
    for _ in range(2, limit + 1):
        fib.append(fib[-1] + fib[-2])
    return fib


def check_pairs(p, limit):
    fib = fibonacci(p*limit)
    # 正の添字 k,l を幾何級数でまとめた係数と、移動後に残る一列を比較。
    pairs = list(combinations(range(2, p+1, 2), 2))
    # x=z² として (r^b x)^a / (1−(r^b x)^p) を次数ごとに展開する。
    def strip(a, b):
        col = [zero]*(limit+1)
        for i in range(a, limit+1, p):
            col[i] = power(a*b) if i == a else col[i-p]*power(b*p)
        return col

    shifts = {(a, b): [root*(x-y) for x, y in zip(strip(a, b), strip(b, a))]
              for a, b in pairs}
    for k in range(1, limit+1):
        for sign in (1, -1):
            step = root*sum((K(sign**k)*t_power(k)*power(j*k)
                             for j in range(p//2)), zero)
            assert (one - power(p*k//2))*K(F(sign**k, fib[k])) == step
        for a, b in pairs:
            left = power(b*k) if (k-a) % p == 0 else zero
            right = power(a*k) if (k-b) % p == 0 else zero
            coeff = root*(left-right)/(one-power(p*k))
            assert (one-power(p*k))*coeff == shifts[a, b][k]
            # Z[φ] に入ることを √5=2φ−1 で検査する。
            cleared = coeff*K(fib[p*k])
            assert cleared == (left-right)/t_power(p*k)
            assert (cleared.x-cleared.y).denominator == 1
            assert (2*cleared.y).denominator == 1
    # 全ての三因子以下の分母に対する §2 の強い整除性。
    prefix = [1]
    for k in range(1, limit+1):
        prefix.append(prefix[-1]*fib[p*k])
    for size in range(1, 4):
        for indices in combinations_with_replacement(range(1, limit+1), size):
            if sum(indices) <= limit:
                assert prefix[sum(indices)] % prod(fib[p*i] for i in indices) == 0
    return len(pairs)


def t_power(k):
    # t² = −q
    return K((-1)**(k//2))*power(k//2)*(t if k % 2 else one)


def solve(rows, rhs):
    """偶数行または奇数行に対応する正方行列。空行列も許す。"""
    mat = [row+[b] for row, b in zip(rows, rhs)]
    for j in range(len(mat)):
        pivot = mat[j][j]
        assert pivot
        mat[j] = [v/pivot for v in mat[j]]
        for i, row in enumerate(mat):
            if i != j:
                mat[i] = [x-row[j]*y for x, y in zip(row, mat[j])]
    return [row[-1] for row in mat]


def check_lifts(n):
    """U³, V³ の任意の z 単項式を固定して、残る三列 1,U,V だけで補正。"""
    length = 3*n
    fib = fibonacci(length)
    f = [F(0)] + [F(1, x) for x in fib[1:length]]
    g = [(-1)**i*x for i, x in enumerate(f)]
    for series in (f, g):
        cube = convolve(convolve(series, series)[:length], series)[:length]
        for j in range(n+1):
            target = [F(0)]*j + cube[:length-j]
            a, b = [F(0)]*(n+1), [F(0)]*(n+1)
            for parity in (0, 1):
                ks = [k for k in range(n+1, length) if k % 2 == parity]
                cols = range(len(ks))
                vals = solve([[f[k-u] for u in cols] for k in ks], [-target[k] for k in ks])
                for u, x in enumerate(vals):
                    a[u] += x/2
                    b[u] += (-1)**(u+parity)*x/2
            af, bg = convolve(a, f), convolve(b, g)
            c = [-target[i]-af[i]-bg[i] for i in range(n+1)]
            den = lcm(*(x.denominator for x in a+b+c))
            # 分母を払った整数係数で原点条件を直接検査。
            ai, bi, ci = ([int(x*den) for x in row] for row in (a, b, c))
            h, k = convolve(ai, f), convolve(bi, g)
            assert all(den*target[i]+h[i]+k[i]+(ci[i] if i <= n else 0) == 0
                       for i in range(length))
    return 2*(n+1)


def check_parameters(D, e, p):
    m = comb(p//2, 2)
    R, B = comb(e+m+2, e), comb(e-3+m+1, e-3)
    assert p % 4 == 0 and e >= 3
    assert R > 128*256**2*D**4*e**4*p**4*B
    H, step = F(32*p, R), F(1, 256*D**2*e**2*p**2)
    assert 6*(F(9, 2) + F(31, R)) < 31
    assert H + p*step + e*(p*p+p)*p*step**2/2 < F(1, 128*D**2*e**2*p)
    assert F(2, e*(p+1)) > F(1, p*e)
    C = F(2*D, 128*D**2*e**2*p)
    assert F(1, p*e)-C > 6*(2*D*e)*C
    assert p*step**2/2 > 2*B*H


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    pairs = sum(check_pairs(p, 24) for p in (4, 8, 12, 16))
    lifts = sum(check_lifts(n) for n in range(1, 13))
    for args in [(4, 3, 10**8), (4, 4, 10**8), (10, 8, 10**10)]:
        check_parameters(*args)
    print(f"OK: {pairs} pairs through z^48, {lifts} cubic lifts for n=1..12, 3 parameter sets.")
