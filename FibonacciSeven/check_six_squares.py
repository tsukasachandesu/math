"""six_squares.md の有限検算。級数は係数で比較し、実数の丸めを用いない。"""
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

from check_dyson import convolve, lucas
from check_gauss_orbit import K, one, power, q, root, t


def check_lambert(limit):
    """t を不定元として H(1)/√5 と L₄(1)/√5 を η/√5 のべきと比較。"""
    xi, h = [0]*(limit+1), [0]*(limit+1)
    for d in range(1, limit+1, 2):
        for a in range(1, limit//d+1, 2):
            chi = (-1)**(a//2)
            xi[a*d] += chi
            h[a*d] += d*d*(chi - (-1)**(d//2))
    cube = convolve(convolve(xi, xi)[:limit+1], xi)
    assert h == [16*u for u in cube[:limit+1]]
    fourth = convolve(cube[:limit+1], xi)[:limit+1]
    lambert = [0]*(limit+1)
    for a in range(1, limit//4+1):
        for m in range(4*a, limit+1, 8*a):
            lambert[m] += a**3
    assert fourth == lambert

    # 六平方と、八平方のうち奇数座標が四つの表現を直接数える。
    theta = [0]*(limit+1)
    for i in range(isqrt(limit)+1):
        theta[i*i] = 2 if i else 1
    counts = [1]
    for _ in range(6):
        counts = convolve(counts, theta)[:limit+1]
    for m in range(3, limit+1, 4):
        assert counts[m] == 160*cube[m]
    counts = [1]
    for i in range(8):
        parity = [u if j%2 == i%2 else 0 for j, u in enumerate(theta)]
        counts = convolve(counts, parity)[:limit+1]
    assert [comb(8, 4)*u for u in counts] == [1120*u for u in fourth]


def check_shift(limit):
    """H の二段移動と L₄ の一段移動を Q(√5) で比較。power(j) = q^j。"""
    fib = [0, 1]
    for _ in range(2*limit):
        fib.append(fib[-1] + fib[-2])
    r = t*t
    for j in range(limit+1):
        v, sign = 2*j+1, K((-1)**j)
        h = K(v*v)*(one/K(fib[v]) - root*sign/K(lucas(v)))
        # [x^j] (1 + 6x + x²)/(1-x)^3
        a = comb(j+2, 2) + 6*comb(j+1, 2) + comb(j, 2)
        rj, Qj = sign*power(j), power(2*j)
        rhs = root*t*K(a)*rj*(one + q*Qj - sign*(one + r*Qj))
        assert (one - r*r*Qj*Qj)*h == rhs
        # L₄ の差分核 x(1+4x+x²)/(1−x)^4, x=(rz)^2。
        if j > 0 and j % 2 == 0:
            i = j//2
            kernel = comb(i+2, 3) + 4*comb(i+1, 3) + comb(i, 3)
            assert (one - Qj)*K(i**3)/K(fib[4*i]) == root*rj*K(kernel)


def check_direction():
    # v=√5 V, w=W, y=Y/c, l=(√5)^3 B。最後の平行移動 u が最高係数から消える例。
    for a, b, d, u in product(range(-2, 3), repeat=4):
        v, w, y = [a, 0, 1], [b, 1], [d, 0, 0, 1]
        w2 = convolve(w, w)
        diff = [i-j for i, j in zip(w2, v)]
        terms = zip([u, 0, 0, 0, 1], convolve(y, w), convolve(w2, w2), convolve(diff, diff))
        coeffs = [6*i - 8*j + 2*k - 3*p for i, j, k, p in terms]
        assert coeffs == [6*u-8*b*d+2*b**4-3*(b*b-a)**2, -4*b**3+12*a*b-8*d, 0, 0, 0]


def count(k):
    # 重み < k の単項式数。余りの一変数を加え、母関数の分母を (1−x^6)^7 に統一。
    num = [1]
    for w in (1, 2, 1, 1, 1, 3, 1):
        num = convolve(num, [int(j % w == 0) for j in range(6)])
    return sum(c*comb((k-1-i)//6+6, 6) for i, c in enumerate(num)
               if i < k and (k-1-i) % 6 == 0)


def check_bounds():
    D, e, s = 4, 10**16, 10**8
    assert e >= 10**12 * D**4 and 1 <= s and s*s <= e
    ell = 2*D
    d, C = 13*e*ell, F(6*ell, 10000*D*D*e*e)
    H0, M = F(2001*s, e**7), F(s, 8192*D*D*e**2)
    assert 6*(162 + H0) < 2000
    assert ell*(H0 + 4*M/s + 46*e*M*M) < C
    assert e*(C + 6*d*C) < F(1, 3) < F(8, 23)
    for k in range(1, 61):
        assert count(k) == sum(comb(k+3-2*j-3*b, 4)
                               for b in range((k+2)//3) for j in range((k-3*b+1)//2))
    scale = 4*2001*8192**2 * D**4
    assert scale*count(38270084) < s*e**3 <= scale*count(38270085)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    check_lambert(511)
    check_shift(64)
    check_direction()
    check_bounds()
    print("OK: t^0..511, H/L4 shifts z^0..64, 625 directions, k_max = 38270084")
