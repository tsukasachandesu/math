"""Exact checks for near.md. Standard library only. Run without -O."""

from fractions import Fraction as F
from itertools import combinations


def plus(x):
    return max(x, F(0))


def integral(f, cuts):
    """Simpson is exact on the pieces here, each of degree at most three."""
    c = sorted(set(cuts))
    return sum((b - a) * (f(a) + 4 * f((a + b) / 2) + f(b)) / 6
               for a, b in zip(c, c[1:]))


def atan_sum(x, n):
    return sum((-1)**i * x**(2*i+1) / (2*i+1) for i in range(n))


def cost(s, L):
    """Integrate the actual positive parts, splitting at saturation points."""
    a, b = 1-s, 1+L
    sat = b/2
    i0 = integral(lambda v: v * min(1, plus(1-v) + plus(b-v)),
                  [F(0), sat, F(1), b])
    assert i0 == (1 + 3*b**3/4)/6
    total = 5*i0
    for g in (F(1, 4), F(3, 4)):
        v0 = sat if s == F(1, 2) else (a+L)/(1+g)
        f = lambda v: v * min(1, plus(b-v) + plus(a-g*v) + plus(s-(1-g)*v))
        assert plus(b-v0) + plus(a-g*v0) + plus(s-(1-g)*v0) == 1
        i = integral(f, [F(0), v0, s/(1-g), a/g, b])
        if s == F(1, 2):
            assert i == (F(20, 9) + 3*b**3/4)/6
        else:
            assert i == (b**3 + a**3/g**2 - (a+L)**3/(1+g)**2)/6
        total += i/2
    # Machin's formula and the alternating-series test.
    pi_low = F("3.141592")
    assert 16 * atan_sum(F(1, 5), 8) - 4 * atan_sum(F(1, 239), 3) > pi_low
    return F(1, 48) + total / pi_low**2


def energy(s, L, x, v):
    return (2*(1-x)+L)*v + F(1, 2)-s + plus(s-v)**2/2


def generic(s, L):
    y = lambda x: max(min(x-1+s, (x-1+s)/2), 2*x-2+s-L)
    a = integral(lambda x: energy(s, L, x, y(x)),
                 [F(0), 1-s, 1-plus(s-2*L)/3, F(1)])
    assert a == L*(s-s*s/4-F(1, 2)) - s**3/24 - plus(s-2*L)**3/72
    return a


def constants(d, s, L, a, bound, threshold):
    C, G, H = cost(s, L), generic(s, L), generic(1-s, L)
    A, B = F(5, 2) - 2*s + (2-s)*L, F(5, 2)-s+L
    E = F(5, 6) - s + s**3/6 + L/2
    for y in [F(0), a, F(1, 4), F(1, 2)]:
        value = (integral(lambda x: energy(s, L, x, x-1+s), [F(0), y])
                 + integral(lambda x: energy(s, L, x, x-y), [y, y+s, F(1)]))
        assert value == E - A*y + B*y**2 - 5*y**3/6
    lam, loss = A-2*B*a+5*a**2/2, B*a*a-5*a**3/3
    eta = E-loss+(d-1)*G - (d*C/2 if s == F(1, 2) else d*(C-H))
    assert lam > 0 and G+lam/2 > E
    assert eta > threshold and bound*eta > lam
    print(f"d={d}, s={s}, lambda={float(lam):.8f}, eta>{threshold}, "
          f"lambda/eta<{bound}")


def drop(h, c, L, a):
    m, y = h-a, c+a-1
    return (L+2)*(m+F(1, 2)-y) + F(m*(m-1), 2) - 2*m*y


def finite(h, c, L):
    """Use twice each exponent in the direct calculation, to keep it integral."""
    poles = list(range(2*c, 2*(c+h), 2))
    nodes = list(range(1, 2*(h+1), 2))
    k = h // 2

    def weight(arr, shift):
        return sum((2*(h-r)+shift)*y - sum(min(i, y) for i in poles)
                   for r, y in enumerate(arr))

    thresholds = []
    count = 0
    for shift in (L, L+2):
        previous = None
        for a in range(k+1):
            base = poles[:a] + nodes[:h-a]
            best = weight(base, shift)
            if a:
                d = drop(h, c, shift, a)
                assert previous - best == 2*d
                thresholds.append(d)
            previous = best
            for pp in combinations(poles, a):
                for nn in combinations(nodes, h-a):
                    arr = sorted(pp + nn)
                    assert all(y >= z for y, z in zip(arr, base))
                    assert weight(arr, shift) - best >= shift*(sum(arr)-sum(base))
                    count += 1
    thresholds.sort()
    assert all(y-x >= F(h, 2) for x, y in zip(thresholds, thresholds[1:]))
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the assertions are checked.")
    constants(2, F("0.5"), F("0.14"), F("0.103"), F("9.684"), F("0.133800"))
    constants(3, F("0.5"), F("0.061"), F("0.0094"), F("106.31"), F("0.014608"))
    constants(2, F("0.0975"), F("0.0825"), F("0.0358"), F("27.9"), F("0.081986"))
    checked = sum(finite(h, c, 2) for h in (3, 5, 7) for c in (1-h, -(h-1)//2))
    checked += finite(8, -6, 4)
    print("Exact configurations checked:", checked)
