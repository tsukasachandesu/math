"""二段の補間。ルーカス数のコーシー行列と全シフトを有理数体上で検算する。"""
from fractions import Fraction as F
from math import gcd, lcm, prod

from check_cubic_index import mul
from check_cubic_lift import blocks, inverse, multipliers, odd_lcm, sequences, series


def reduced_factorial(fib, lucas, length):
    result = 1
    for j in range(1, length+1):
        value = lucas[j//(j & -j)]
        odd = value//(value & -value)
        term, rem = divmod(fib[2*j], odd)
        assert rem == 0
        result *= term
    return result


def inner_inverse(fib, lucas, r):
    """零和条件で一列を除いた逆行列を積公式によらず計算して照合する。"""
    def a(i):
        return F(5*fib[2*i+1], lucas[2*i+1])

    I, J = range(r), range(r, 2*r)
    mat = [[a(k-v)-a(k-r) for v in I] for k in J]
    for k, row in zip(J, mat):
        for v, val in zip(I, row):
            assert val == F(-10*fib[2*(r-v)], lucas[2*(k-v)+1]*lucas[2*(k-r)+1])
    inv = inverse(mat)
    M = 10*5**(r-1)*prod(reduced_factorial(fib, lucas, l) for l in (r-1, r))
    for v in I:
        for k, entry in zip(J, inv[v]):
            num = prod(lucas[2*(b-v)+1] for b in J)
            num *= prod(lucas[2*(k-b)+1] for b in range(r+1) if b != v)
            den = 10*5**(r-1)
            den *= prod(fib[2*abs(k-b)] for b in J if b != k)
            den *= prod(fib[2*abs(v-b)] for b in range(r+1) if b != v)
            assert abs(entry) == F(num, den)
            assert (M*entry).denominator == 1
    return inv, M


def first_denominators():
    """(N9) の三つの差と (N10) で用いる最小出現添字を検算する。"""
    # π < 22/7 から得る有理下界を使う。
    k = 2*F(7, 22)**2
    a, b, w = F(5, 4), F(11, 20), F(1, 10000)
    assert k*(((3-a)**2-a**2)/4-25*a*a/128) > F(14, 1000)
    assert k*(((a-b)**2-b**2)/16-b*b/64) > F(14, 10000)
    assert k*((b-w)/8)**2 > F(95, 100000)
    fib, lucas = sequences(90)
    prev, prim = 1, 1
    for d in range(1, 44, 2):
        # 既出の素因子をそのすべての重複度まで取り除く。
        J = lucas[d]
        while (g := gcd(J, prev*10)) != 1:
            J //= g
        assert fib[2*d] % J == 0 and gcd(J, prod(fib[1:2*d])) == 1
        lead = F(5*fib[d], lucas[d])
        if d > 1:
            lead -= F(5*fib[d-2], lucas[d-2])
        assert lead.denominator % J == 0
        prim *= J
        prev = lcm(prev, lucas[d])
        assert prev % prim == 0 and (4*lcm(*range(1, d+1))) % (prev//prim) == 0
    print("OK: first denominators through d=43 and three lower-bound constants.")


def check(n):
    m, N = n//4, 3*n
    r = 3*m//10
    fib, lucas = sequences(N+1)
    Q = series(fib, lucas, N)
    inv, M = inner_inverse(fib, lucas, r)
    _, E = multipliers(fib, lucas, m)
    systems = blocks(fib, m, E)
    bounds = (4*(m-r)+7, 4*(m+r)//3+3, 6*m//7+1, 2*r+1)
    D = M*prod(odd_lcm(lucas, bound) for bound in bounds)
    scale = 2*D*E

    def a(j):
        return F(5*fib[2*j+1], lucas[2*j+1])

    def d(j):
        return a(j)-(a(j-1) if j else 0)

    memo = {}
    negative = 0
    for u in range(n-27):
        H = (n-u-20)//8
        L = H//2+1
        negative += H < r
        # C,D0 は y のローラン多項式だが z への復元後は全て非負次数。
        if H not in memo:
            rhs = [-sum(d(l)*a(k-2*l) for l in range(L, k//2+1))
                   for k in range(H, H+r)]
            coeff = [sum(x*y for x, y in zip(row, rhs)) for row in inv]
            C = {H-r+v: c for v, c in enumerate(coeff+[-sum(coeff)])}
            D0 = {j: -sum(c*a(j-h) for h, c in C.items() if h <= j)
                  for j in range(H-r, H)}
            assert sum(C.values()) == 0
            cp = M*odd_lcm(lucas, 2*r+1)*odd_lcm(lucas, H+r+1)
            assert all((cp*c).denominator == 1 for c in C.values())
            assert all((D*c).denominator == 1 for c in D0.values())
            memo[H] = C, D0
        C, D0 = memo[H]

        # Q_1, Q_2, Q_4 は (B2) と独立に二重和から作った系列を使う。
        row = [F(0)]*u+Q[4][:N-u]
        for j in range(L):
            row[u+8+16*j] -= d(j)
            assert (D*d(j)).denominator == 1
        for j, c in C.items():
            assert 0 <= u+8+8*j <= n-12 and (D*c).denominator == 1
            row[u+8+8*j] += c
        row = mul(Q[2], row)
        for j, val in D0.items():
            k = u+12+8*j
            assert 0 <= k and k+8 <= n-4
            row[k] += val
            row[k+8] -= val
        assert not any(row[:u+12+8*(H+r)])
        raw = mul(Q[1], row)
        assert all((D*x).denominator == 1 for x in raw)
        b = (u+14) % 4
        assert all(j % 4 == b or not x for j, x in enumerate(raw))

        # 最後の二つの偶奇ブロックを解き、U_4,V_4 の全係数を整数化。
        A, B = [F(0)]*m, [F(0)]*m
        for T, matrix in systems:
            for v, line in enumerate(matrix):
                val = -sum(x*raw[4*k+b] for x, k in zip(line, T))
                A[v] += val/2
                B[v] += (-1)**(T.start-v)*val/2
        assert all((scale*x).denominator == 1 for x in A+B)
        for k in range(3*m):
            residue = raw[4*k+b]+sum((A[v]+(-1)**(k-v)*B[v])/fib[k-v]
                                     for v in range(min(k, m)))
            if k < m:
                assert (scale*residue).denominator == 1
            else:
                assert residue == 0
    print(f"n={n}: {n-27} shifts, including {negative} cases H < r, "
          f"{scale.bit_length()}-bit multiplier")
    return n-27


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    first_denominators()
    fib, lucas = sequences(150)
    for r in range(1, 25):
        inner_inverse(fib, lucas, r)
    total = sum(check(n) for n in (48, 52, 56, 64, 72, 80, 100))
    print(f"OK: 24 inverse blocks, {total} two-stage integral lifts.")
