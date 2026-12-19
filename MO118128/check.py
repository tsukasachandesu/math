"""Finite checks for MO 118128. Run with Python 3.10+ and assertions enabled."""

from fractions import Fraction
from math import factorial, gcd, isqrt


def valuation(n, prime):
    """The prime-adic valuation of a nonzero integer."""
    assert n != 0
    exponent = 0
    while n % prime == 0:
        n //= prime
        exponent += 1
    return exponent


def check_denominators():
    cases = [(2, 3), (1, 2), (3, 4), (2, 5), (5, 6),
             (7, 9), (1, 7), (11, 15), (19, 28)]
    checked = 0
    for a, b in cases:
        s = Fraction(a, b)
        # Column sums of F_0, in reverse order.
        previous, current = Fraction(1), Fraction(1)
        for n in range(1, 400):
            previous, current = current, (2*n - 1)*s*current + previous
            if n <= 20:
                assert current == sum(
                    Fraction(factorial(n+k), factorial(k)*factorial(n-k))*(s/2)**k
                    for k in range(n+1)
                )
            for p in (2, 3, 5, 7):
                if b % p or n < p or p**valuation(n, p) != n:
                    continue
                expected = (0 if p == 2 else (n-1)//(p-1)) - n*valuation(b, p)
                actual = valuation(current.numerator, p) - valuation(current.denominator, p)
                assert actual == expected, (s, n, p, actual, expected)
                checked += 1
    return checked


# Two-by-two matrices are recorded in row-major order.
def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h


def finite_cf(num, den, sign):
    """Choose the expansion with matrix determinant -sign, including integers."""
    word = []
    while den:
        digit, remainder = divmod(num, den)
        word.append(digit)
        num, den = den, remainder
    if (-1)**len(word) != -sign:
        word[-1] -= 1
        word.append(1)
    return word


def step(state, c, sign):
    a, b, d = state
    word = finite_cf(a*c + b, d, sign)
    matrix = (1, 0, 0, 1)
    for digit in word:
        matrix = multiply(matrix, (digit, 1, 1, 0))
    p, prev_p, q, prev_q = matrix
    assert p*prev_q - q*prev_p == -sign and d % q == 0
    new = d//q, -a*prev_q, a*q
    aa, bb, dd = new
    assert aa*dd == a*d and -dd <= bb <= 0
    assert sign == -1 or bb > -dd
    assert multiply(matrix, (aa, bb, 0, dd)) == (a*c + b, sign*a, d, 0)
    return word, new


def check_signs():
    checked = 0
    for sign in (1, -1):
        for a in range(1, 8):
            for d in range(1, 12):
                for b in range(1-d, 1):
                    for c in range(3*d, 4*d):
                        word, state = step((a, b, d), c, sign)
                        shifted, same = step((a, b, d), c + 2*a*d, sign)
                        assert state == same and word[1:] == shifted[1:]
                        assert shifted[0] - word[0] == 2*a*a
                        assert min(word) >= 1
                        assert (len(word) - 1) % 2 == (sign == -1)
                        checked += 1
    return checked


def shortest_period(digits):
    """At i + t*length the value is base_i + t*slope_i.

    A shift is an affine period iff it preserves both the slope and the
    intercept in the absolute index. The shortest such shift divides length.
    """
    length = len(digits)
    labels = [(slope, length*base - i*slope)
              for i, (base, slope) in enumerate(digits)]
    divisors = set()
    for d in range(1, isqrt(length)+1):
        if length % d == 0:
            divisors.update((d, length//d))
    return next(p for p in sorted(divisors) if labels == labels[p:] + labels[:p])


def check_multiple(u, v):
    modulus = 2*u*v
    # Row Hermite form of M_0. The chosen representative of B lies in (-K,0].
    b = next(t for t in range(1-modulus, 1)
             if (t-1) % (2*v) == 0 and (t+1) % (2*u) == 0)
    state = (1, b, modulus)
    matrix = (u, u, v, -v)
    seen = {}
    blocks = []
    k = 0
    while True:
        c = 4*k + 2
        key = (state, c % modulus)
        if key in seen:
            break
        seen[key] = k
        a, _, d = state
        word, state = step(state, c, 1)
        matrix = tuple(t % modulus for t in multiply(matrix, (c, 1, 1, 0)))
        columns_agree = matrix[0] == matrix[1] and matrix[2] == matrix[3]
        assert (word[1:] == [modulus-1, 1]) == columns_agree
        if columns_agree and modulus % 4 == 0:
            assert (k + u) % 2 == 0
        blocks.append((word, a, d))
        k += 1

    cycle = blocks[seen[key]:]
    digits = []
    for word, a, d in cycle:
        slope, rem = divmod(4*len(cycle)*a, d)
        assert rem == 0 and slope > 0
        digits.append((word[0], slope))
        digits.extend((value, 0) for value in word[1:])
    # An early leading digit can be nonpositive. Moving forward by whole
    # cycles makes it positive without changing the period or constant digits.
    assert max(value for value, slope in digits if slope == 0) == modulus-1
    period = shortest_period(digits)
    assert (period % 2 == 0) == ((u+v) % 2 == 1), (u, v, period)
    return period


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are checked.")
    print("Prime-power valuations:", check_denominators())
    print("Signed block identities:", check_signs())
    periods = {(u, v): check_multiple(u, v)
               for u in range(1, 33) for v in range(1, 33) if gcd(u, v) == 1}
    assert len(periods) == 647
    assert [periods[pair] for pair in ((1, 1), (1, 2), (1, 3), (2, 3))] == [3, 6, 9, 20]
    print("Coprime pairs (height and minimal period parity):", len(periods))
