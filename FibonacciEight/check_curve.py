"""curve.md (1) と defect.md §§1–3 の有限検算。無限級数の値は使わない。"""
from fractions import Fraction
from math import comb


class K:
    """a + b√5。二成分とも有理数で保持する。"""
    def __init__(self, a=0, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    def __eq__(self, z):
        z = lift(z)
        return (self.a, self.b) == (z.a, z.b)

    def __neg__(self):
        return K(-self.a, -self.b)

    def conjugate(self):
        return K(self.a, -self.b)

    def __add__(self, z):
        z = lift(z)
        return K(self.a + z.a, self.b + z.b)

    __radd__ = __add__

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return -self + z

    def __mul__(self, z):
        z = lift(z)
        return K(self.a*z.a + 5*self.b*z.b, self.a*z.b + self.b*z.a)

    __rmul__ = __mul__

    def __truediv__(self, z):
        z = lift(z)
        norm = z.a*z.a - 5*z.b*z.b
        return self * K(z.a / norm, -z.b / norm)

    def __rtruediv__(self, z):
        return lift(z) / self

    def __pow__(self, n):
        if n < 0:
            return (1 / self) ** (-n)
        if n == 0:
            return K(1)
        half = self ** (n // 2)
        return half * half * (self if n % 2 else 1)


def lift(x):
    return x if isinstance(x, K) else K(x)


pi5 = K(0, 1)
t = (pi5 - 1) / 2
r = t*t
Q, q = r*r, -r


def check_series(limit):
    """五関数の定義から差分式の z^j 係数を照合する。"""
    fib = [0, 1]
    for _ in range(2*limit):
        fib.append(fib[-1] + fib[-2])
    for j in range(limit + 1):
        g = Fraction(1, fib[2*j]) if j else 0
        k = j*g if j % 2 else 0
        odd = Fraction(1, fib[2*j+1])
        gs = pi5*r*Q**j / (1 - r*Q**j)
        js = pi5*t*(-r)**j / (1 - r*Q**j)
        assert (1 - Q**j)*g == (pi5*r**j if j else 0)
        assert (1 - Q**j)*k == (pi5*j*r**j if j % 2 else 0)
        assert (1 - q*Q**j)*odd == pi5*t*r**j
        assert (1 - r*Q**j)*gs == pi5*r*Q**j
        assert (1 - r*Q**j)*js == pi5*t*(-r)**j
        assert gs.conjugate() == gs + pi5 and js.conjugate() == -js


def step(z, point):
    """curve.md (1) の五座標を一段進める。"""
    g, k, odd, gs, js = point
    x = r*z
    return (g - pi5*x/(1-x), k - pi5*x*(1+x*x)/(1-x*x)**2,
            (odd - pi5*t/(1-x))/q, (gs - pi5*r/(1-Q*z))/r,
            (js - pi5*t/(1+x))/r)


def b(x):
    return (-pi5*r*x*x/(1-r*x*x), -pi5*t*x/(1-r*x*x),
            -pi5*r*x/(1-Q*x*x), -pi5*t*x/(1+r*x*x))


def check_shifts(pairs):
    # S と Z の代わりに任意の入力を使う。奇数段の J だけ符号が反転。
    for S, Z in [(K(), K()), (K(3, -1), K(2, 1)), (t, 1/pi5)]:
        point = (S-Z, Z*Z/pi5, Z, S-Z, Z)
        offsets = []
        for m in range(2*pairs+1):
            u, _, w, a, h = point
            offsets.append((u+Z, q**m*w-Z, r**m*a+Z, r**m*h-Z))
            point = step(Q**m, point)
        assert offsets[0] == (S, K(), S, K())
        for m in range(2*pairs-1):
            x, eps = r**m, (-1)**m
            y = tuple(v + s1*a + s2*c for v, a, c, s1, s2 in
                      zip(offsets[m], b(x), b(r*x),
                          (1, eps, 1, 1), (1, -eps, 1, 1)))
            assert y == offsets[m+2]


def mul(p, q):
    """Z の昇べき順。"""
    ans = [K()] * (len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b0 in enumerate(q):
            ans[i+j] += a*b0
    return ans


def check_corner(e, k):
    # P = (UVT)^e (WR)^(e-k) (R+W)^k を単項式に展開してから代入。
    # 原点や高さの条件を仮定しない、方向次数の計算用の例である。
    terms = {(e, e, e-k+j, e-j, e): comb(k, j) for j in range(k+1)}
    h = max(sum(i*w for i, w in zip(idx, (1, 2, 1, 1, 1))) for idx in terms)
    assert 6*e - h == k
    x = t
    for y2 in [0, 7]:
        # (y1,y3,y4,y5)=(1,2,3,4)。y2 を変えても最高係数は変わらない。
        coords = [[1, -1], [y2, 0, 1/pi5], [2/x, 1/x],
                  [3/x, -1/x], [4/x, 1/x]]
        total = [K()] * (h+1)
        for idx, coeff in terms.items():
            term = [K(coeff)]
            for exponent, linear in zip(idx, coords):
                for _ in range(exponent):
                    term = mul(term, linear)
            for j, value in enumerate(term):
                total[j] += value
        b0 = max(j for j, a in enumerate(total) if a != 0)
        assert h - b0 == k and b0 == 6*e - 2*k
        assert total[b0] == (-5)**k / (pi5**e * x**(3*e-k))


def check_constants():
    D, e, s = 4, 10**16, 10**8
    assert e >= 10**12 * D**4 and 1 <= s and s*s <= e

    def left(k):
        return 4*2001*8192**2 * D**4 * comb(k+3, 4)

    assert left(600) == 749989557654593627750400
    assert left(600) < left(644) < s*e <= left(645)
    print(f"defect (1): {left(600)} < {s*e}, k_max = 644")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    check_series(32)
    check_shifts(12)
    for k in range(5):
        check_corner(4, k)
    check_constants()
    print("OK: 5 series through z^32, 3 initial pairs through m=24,"
          " corner defects 0..4 for two y2 values.")
