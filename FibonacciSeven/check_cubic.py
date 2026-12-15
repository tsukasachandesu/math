"""Finite checks for cubic.md. Run with normal Python 3 (assertions enabled)."""

from fractions import Fraction as F
from math import prod


def positive(x):
    return max(x, 0)


def simpson(poly, a, b):
    # All integrands here are quadratic on the interval.
    return (b-a) * (poly(a) + 4*poly((a+b)/2) + poly(b)) / 6


def atan_sum(x, length):
    return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(length))


def check_constants():
    ell = F(3, 50)
    half = F(1, 2)
    split = F(5, 6) + 2*ell/3
    f = lambda x, u: (2*(1-x)+ell)*u + half*positive(half-u)**2
    E = sum(simpson(lambda x: f(x, x), lo, hi)
            for lo, hi in [(F(0), half), (half, F(1))])
    G = (simpson(lambda x: f(x, x-half), F(0), half)
         + simpson(lambda x: f(x, (x-half)/2), half, split)
         + simpson(lambda x: f(x, 2*x-3*half-ell), split, F(1)))
    assert E == F(461, 1200)
    assert G == F(-21871, 2250000)
    p = F(333, 106)
    assert 16*atan_sum(F(1, 5), 6) - 4*atan_sum(F(1, 239), 3) > p
    upper = F(1, 48)+(F(7, 4)+F(11, 54)+F(3, 4)*((1+ell)**3-1))/p**2
    assert E + 2*G - 3*upper/2 - F(5, 339) == F(510828079, 56387056500000)
    assert 3*(1+ell)/2 < F(1591, 1000) < 108*F(5, 339)
    print("Integrals and rational margins verified")


def exponent(h, L, n):
    def V(m):
        r = (h-1)//m
        return r*h - r*(r+1)*m//2

    R = positive(h+L+1-n)
    if n % 4 != 2:
        return min(h, V(n)+R)
    count = positive(2*h-n) + positive(2*h-3*n)
    assert count % 4 == 0
    return V(n)-V(2*n)+min(h, R+count//4)


def check_rounding():
    for h in range(1, 502, 2):
        L = 2*(3*h//100)
        assert 0 <= 3*h-50*L < 100
        for n in range(1, 2*h+3):
            delta = exponent(h, L, n) - exponent(h, 0, n)
            approx = (positive(h+L-n)-positive(h-n)
                      - positive(h+L-2*n)+positive(h-2*n))
            assert abs(delta-approx) <= 2
            if n > 2*h:
                assert exponent(h, L, n) == 0
            if n % 4 == 2:
                k = h//2
                for s in ((n-2)//4, (3*n-2)//4):
                    count = positive(k-s)+positive(k-n+s+1)
                    assert 4*count == positive(2*h-n)+positive(2*h-3*n)
    print("Rounding and exceptional classes verified for odd h <= 501")


# Exact calculation in Q(phi) using phi^2 = 1 + phi.
class K:
    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __neg__(self):
        return K(-self.a, -self.b)

    def __add__(self, other):
        return K(self.a+other.a, self.b+other.b)

    def __sub__(self, other):
        return self+(-other)

    def __mul__(self, other):
        return K(self.a*other.a+self.b*other.b,
                 self.a*other.b+self.b*other.a+self.b*other.b)

    def inverse(self):
        norm = self.a**2+self.a*self.b-self.b**2
        return K((self.a+self.b)/norm, -self.b/norm)

    def __truediv__(self, other):
        return self * other.inverse()

    def __pow__(self, n):
        if n < 0:
            return self.inverse()**(-n)
        if not n:
            return K(1)
        square = self*self
        return (square**(n//2)) * (self if n % 2 else K(1))


def determinant(rows):
    size = len(rows)
    result = K(1)
    for i in range(size):
        for j in range(i, size):
            if rows[j][i].a or rows[j][i].b:
                if i != j:
                    rows[i], rows[j] = rows[j], rows[i]
                    result = -result
                break
        else:
            return K(0)
        pivot = rows[i][i]
        result = result*pivot
        for j in range(i+1, size):
            coef = rows[j][i]/pivot
            for k in range(i+1, size):
                rows[j][k] = rows[j][k]-coef*rows[i][k]
    return result


def check_polynomial(h, L):
    a = K(0, 1)
    U = -(a*a)
    root5 = a+a-K(1)
    J = range(-(h//2), h//2+1)
    A = {0: K(0)}
    for i in range(h//2):
        A[i+1] = A[i]+(a*U**i-K(1)).inverse()
        A[-i-1] = A[-i]-(a*U**(-i-1)-K(1)).inverse()
    M = {v: a**(-v)*U**v/(U**v-K(1)) for v in range(1, h+L+1)}
    vandermonde = prod((U**l-U**j for l in J for j in J if j < l), start=K(1))

    fib = [0, 1]
    for _ in range(2, 2*h+1):
        fib.append(fib[-1]+fib[-2])
    c = {}
    B = 5**h
    for n in range(3, 2*h+1):
        # Invert F_n = product of c_d over divisors d >= 3 of n.
        c[n] = F(fib[n], prod(c[d] for d in c if n % d == 0))
        assert c[n].denominator == 1
        B *= c[n]**exponent(h, L, n)

    values = []
    for z in range(h+1):
        rows = [[U**(i*j)*(K(z)/root5-A[j]) -
                 sum((U**((i-v)*j)*M[v] for v in range(1, i+1)), K(0))
                 for j in J] for i in range(L+1, L+h+1)]
        val = K(B)*root5**h*determinant(rows)/vandermonde
        assert not val.b
        values.append(val.a)

    # Recover all coefficients by ordinary Lagrange interpolation.
    coeffs = [F(0)]*(h+1)
    for i, val in enumerate(values):
        row = [val]
        for j in range(h+1):
            if i == j:
                continue
            row = [(x-j*y)/(i-j) for x, y in zip([F(0)]+row, row+[F(0)])]
        coeffs = [x+y for x, y in zip(coeffs, row)]
    assert coeffs[-1] == B
    assert all(x.denominator == 1 for x in coeffs)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("検算には -O を外して実行してください。")
    check_constants()
    check_rounding()
    for h, L in [(1, 0), (3, 0), (5, 0), (7, 0), (7, 2)]:
        # The last pair tests a nonzero shift separately from the rounding rule.
        check_polynomial(h, L)
        print(f"Integer coefficients verified for h={h}, L={L}")
