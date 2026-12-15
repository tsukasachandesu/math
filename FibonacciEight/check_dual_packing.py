"""cubic_profile.md の双対格子、極の係数、二進格子を丸めなしで検算する。"""
from fractions import Fraction as F
from itertools import product
from math import floor

from check_cubic_index import full_rank
from check_curve import K, pi5


def packing(B, m, Q):
    """Λ={(z,Q(v-z/m))} で短い z≠0 のない例。全組の像を列挙する。"""
    assert Q % m == 0 and Q//m > B and m > B
    assert all(Q//m * min(z, m-z) > B for z in range(1, B+1))
    eta = F(4, B)
    M = floor(1/(8*eta))
    assert M > 1 and m % M == 0
    # 双対点 (c/m,b/Q) の条件は c≡b (mod m)。
    small = [(c, b) for c in range(-floor(m*eta), floor(m*eta)+1)
             for b in range(-floor(Q*eta), floor(Q*eta)+1)
             if (c-b) % m == 0 and ((Q//m)*c)**2+b*b <= (Q*eta)**2]
    assert len(small) > 1
    image = set()
    for t in range(M):
        k = m*t//M
        # v_z=(k/m,k/Q) は z=(t/M,0) の近くの双対点。
        assert F(k, Q) <= eta
        for c, b in small:
            assert F(k+c, m)-F(t, M) == F(c, m)
            assert abs(k+b) <= 2*Q*eta
            assert k+b not in image
            image.add(k+b)
    assert len(image) == M*len(small) <= 2*floor(2*Q*eta)+1
    return len(image)


def index_two(B):
    Q, eta = B**3, F(4, B)
    M = B//32
    assert M*4*eta < 1 and eta < F(1, 2)
    # b が奇数なら、水平成分の最小絶対値は 1/2。
    large = 2*floor(2*Q*eta)+1
    small = 2*floor(Q*eta/2)+1
    if B == 256:
        assert small == sum((b % 2 * (Q//2))**2+b*b <= (Q*eta)**2
                            for b in range(-floor(Q*eta), floor(Q*eta)+1))
    assert large < M*small and Q > B and 2 <= B


def root_sum(p, exps):
    """p が 2 のべきのとき、原始 2p 乗根 ω のべきの和を ω^p=-1 で計算。"""
    assert p & (p-1) == 0
    ans = [0]*p
    for v in exps:
        j = v % (2*p)
        ans[j % p] += 1 if j < p else -1
    assert not any(ans[1:])
    return ans[0]


def fourier(p):
    """M_i の極の指示関数と、符号付き単項式の三乗を逆変換する。"""
    phi = (1+pi5)/2
    for i in (1, 2, 4):
        for b in (2, 6):
            amplitude = 1-phi**(4*i*b)
            for v in range(2*p):
                terms = ((2*i-v)*j for j in range(2*p) if 4*i*j % (2*p) == 0)
                actual = amplitude*F(p//i * root_sum(p, terms), 2*p)
                expected = 2*amplitude if v % (4*i) == 2*i else K()
                assert actual == expected
                # A=a+b√5 は a-b, 2b が整数なら Z[φ] に入る。
                assert (actual.a-actual.b).denominator == (2*actual.b).denominator == 1
    for c in (2, p, p-2):
        for v in range(2*p):
            assert root_sum(p, ((6*c-v)*j for j in range(2*p))) == 2*p*int(v == 6*c % (2*p))


def residue_rank(p, nu, J):
    """D(z)Y³ 上の 2pJ 本のトレースの整数行列を作り、素数一つで全行階数を検証。"""
    n, prime = 9*(p+56)*J, 1_000_003
    groups = {}
    for a, b in product(range(2, p+1, 2), repeat=2):
        A, B = (a-1) % nu+1, (b-1) % nu+1
        if A < B:
            groups.setdefault((A, B, (a+b) % p), []).append((a, b))
    width = 4*p*J
    assert width <= n
    # Tr(φ^d) はルーカス数。巨大な整数になる前に還元する。
    lucas = [2, 1]
    for _ in range(n*n//(3*(p+56))+2*J*width):
        lucas.append((lucas[-1]+lucas[-2]) % prime)
    matrix = [[0]*(width*len(groups)) for _ in range(2*p*J)]
    for j in range(1, J+1):
        b = 2*j
        k = n*n//(3*(p+56))-3*j*n
        for col, ((A, B, s), group) in enumerate(groups.items()):
            # 固定した極に残る幾何級数を元の対のリストから取り出す。
            res = [(1, a) for a, l in group if (l-b) % p == 0]
            res += [(-1, l) for a, l in group if (a-b) % p == 0]
            sign = int((b-B) % nu == 0)-int((b-A) % nu == 0)
            assert res == ([(sign, (s-b-1) % p+1)] if sign else [])
            if not res:
                continue
            for d in range(width):
                v = (d+6*res[0][1]) % (2*p)
                matrix[2*p*(j-1)+v][width*col+d] = (sign*lucas[k+b*d]) % prime
    full_rank(matrix, prime)
    return len(matrix)


def binary(a, bits):
    """共通分母 2^bits で非自明な符号付き和が全成分で整数になることを排除。"""
    for coeffs in product((-1, 0, 1), repeat=a*bits):
        if not any(coeffs):
            continue
        sums = [sum(coeffs[j*bits+i]*2**i for i in range(bits)) for j in range(a)]
        assert any(z % 2**bits for z in sums)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    images = sum(packing(B, 2*B, (2*B)**2) for B in (128, 256, 512))
    for b in (256, 512, 1024, 2**20):
        index_two(b)
    for p in (8, 16, 64):
        fourier(p)
    rows = sum(residue_rank(*params) for params in ((8, 4, 3), (8, 8, 2), (16, 8, 2)))
    binary(2, 4)
    p = nu = 64
    h, delta = F(1, 1100*(p+56)), F(1, 275*nu*(p+56))
    area = F(p, 3)*(F(1, 3*(p+56))-h)**2
    assert area == F(1203409, 7350750000)
    assert area > 45_000_000*delta*h
    print(f"OK: {images} distinct translates over 3 grids, 4 index-two examples, "
          f"Fourier coefficients, {rows} independent trace rows, binary separation.")
