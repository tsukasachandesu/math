"""pole_crt.md の有限検算。Python 3.10 以上、標準ライブラリのみ。

K=Q(√5) の演算は同じディレクトリの check_gauss_orbit.py を使う。
実際の S は使わず、(C1) を満たす整数多項式を補間で作る。
"""
from itertools import permutations, product
from math import comb, gcd, lcm, prod

from check_gauss_orbit import K, mul, one, power, q, root, t, zero


def shifts(J):
    T = {0: zero}
    for i in [*range(J), *range(-1, -J-1, -1)]:
        x = t*power(i)
        y = root*x/(one-x)
        if i >= 0:
            T[i+1] = T[i] + y
        else:
            T[i] = T[i+1] - y
    return T


def primitive(fib, u):
    """B_u の素数冪を (ℓ, ℓ^h) の形で返す。"""
    b = fib[u]
    for a in [2, 5, *fib[1:u]]:
        while (d := gcd(b, a)) > 1:
            b //= d
    p = 3
    while p*p <= b:
        if b % p == 0:
            prime_power = 1
            while b % p == 0:
                b //= p
                prime_power *= p
            yield p, prime_power
        p += 2
    if b > 1:
        yield b, b


def residue(x, n):
    return x.numerator * pow(x.denominator, -1, n) % n


def endpoints(u, p, modulus, T):
    """両素点で q の位数と極、T_i の分母を独立に調べる。modulus は ℓ^h。"""
    assert (p-1) % u == 0
    # 1−tq^j のノルムが ℓ で割れる j から √5 の一方の像を求める。
    a = one - t*power((u-2)//4)
    s = -residue(a.x/a.y, p) % p
    assert (s*s-5) % p == 0
    n = modulus*p
    while (s*s-5) % n:
        s = (s - (s*s-5)*pow(2*s, -1, n)) % n
    for w in (s, -s):
        x = (w-1)*pow(2, -1, n) % n
        y = -x*x % n
        assert pow(x, u, modulus) == 1 and pow(y, u, modulus) == 1 and pow(y, u, n) != 1
        assert len({pow(y, i, p) for i in range(u)}) == u
        poles = set()
        for j in range(-u, u):
            d = (1 - x*pow(y, j, n)) % n
            if d % p == 0:
                assert d % modulus == 0 and d != 0
                poles.add(j)
        vals = {}
        for i in range(-u, u):
            b = K(modulus)*T[i]
            vals[i] = (residue(b.x, modulus) + w*residue(b.y, modulus)) % modulus
        for i in range(u):
            j, = poles.intersection(range(i-u, i))
            assert abs(2*j+1) in (u//2, 3*u//2)
            left, right = (i-u, i) if j < 0 else (i, i-u)
            assert vals[left] % p != 0 and vals[right] == 0


def interpolate(J, T, extra):
    """H=Σ C_i ∏_{j≠i}(z−q^j) ((Y+T_i)^2−2) A_i(Y) の原始部分。"""
    rows = [[zero]*(2*J+1) for _ in range(3+extra)]
    for i in range(-J, J+1):
        g = [T[i]*T[i]-K(2), K(2)*T[i], one]
        c = lcm(*(a.denominator for x in g for a in (x.x, x.y)))
        if extra:
            g = mul(g, [one, K(i*i)])
        w = [K(c)]
        for j in range(-J, J+1):
            if i != j:
                w = mul(w, [zero-power(j), one])
        for row, x in zip(rows, g):
            for j, a in enumerate(w):
                row[j] = row[j] + a*x
    assert all(x.y == 0 and x.x.denominator == 1 for row in rows for x in row)
    content = gcd(*(x.x.numerator for row in rows for x in row))
    H = [[x.x.numerator//content for x in row] for row in rows]
    assert any(H[-1]) and (sum(H[-1]) == 0) == extra
    for i in range(-J, J+1):
        v = [sum((K(a)*power(i*j) for j, a in enumerate(row)), zero) for row in H]
        assert any(x != zero for x in v)
        # G(Y+T_i) で割る。H^M の k 階ハッセ微分では少なくとも M−k 個残る。
        for j in range(len(v)-1, 1, -1):
            v[j-1] = v[j-1] - K(2)*T[i]*v[j]
            v[j-2] = v[j-2] - (T[i]*T[i]-K(2))*v[j]
        assert v[:2] == [zero, zero]
    return H


def resultant(A, l, wrap):
    """K[z]/(z^l−wrap) 上の A 倍の行列式。"""
    col = [zero]*l
    for j in reversed(range(len(A))):
        col[j % l] = col[j % l]*wrap + K(A[j])
    total = zero
    for perm in permutations(range(l)):
        sign = (-1)**sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        term = K(sign)
        for i, j in enumerate(perm):
            term = term * col[(j-i) % l] * (wrap if j < i else one)
        total = total + term
    return total


def check_crt(J, T, M, extra, B):
    H = interpolate(J, T, extra)
    P = [[1]]
    for _ in range(M):
        nxt = [[0]*(len(P[0])+2*J) for _ in range(len(P)+len(H)-1)]
        for i, row in enumerate(P):
            for j, other in enumerate(H):
                for x, a in enumerate(row):
                    for y, b in enumerate(other):
                        nxt[i+j][x+y] += a*b
        P = nxt
    tests = sharp = norm_only = 0
    for u, modulus in B.items():
        if u > J or modulus == 1:
            continue
        for b in range(2*M):
            a, m = P[-1-b], M-b//2
            for k in range(m):
                d = modulus**(m-k)
                for r in range(u):
                    coeff = sum(comb(j, k)*x for j, x in enumerate(a[r::u]))
                    assert coeff % d == 0
                    sharp += coeff % (modulus*d) != 0
                A = [comb(j, k)*a[j] for j in range(k, len(a))]
                for l, v in [(1, 1), (2, 1), (3, 2), (4, 1), (5, 1)]:
                    if gcd(l, u//2) != 1:
                        continue
                    for base, sign, eps in product((q, t) if l % 2 else (t,), (-1, 1), (-1, 1)):
                        w = prod([base]*v, start=one)
                        R = resultant(A, l, K(eps)*(w if sign > 0 else one/w))
                        # Z[φ] への所属は 2y, x−y の整性と同値。
                        assert R != zero
                        divisible = (2*R.y/d).denominator == ((R.x-R.y)/d).denominator == 1
                        if l % 2:
                            assert divisible
                        else:
                            norm_only += not divisible
                        assert R.norm() % (d*d) == 0
                        tests += 1
    assert sharp > 0 and norm_only > 0
    return tests, sharp, norm_only


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    fib = [0, 1]
    for _ in range(2, 99):
        fib.append(fib[-1]+fib[-2])
    T = shifts(98)
    B, count = {}, 0
    for u in range(2, 99, 4):
        factors = list(primitive(fib, u))
        B[u] = prod(m for p, m in factors)
        for p, m in factors:
            endpoints(u, p, m, T)
            count += 2*u
    assert (B[2], B[6], B[10], B[14]) == (1, 1, 11, 29)
    cases = [check_crt(10, T, 3, False, B), check_crt(14, T, 2, True, B)]
    tests, sharp, norm_only = map(sum, zip(*cases))
    print(f"端点の組 {count} 例、補間多項式 {len(cases)} 例、"
          f"終結式 {tests} 例（ノルムだけで割り切れるもの {norm_only} 例）、"
          f"合同の指数が鋭い係数 {sharp} 個を確認")
