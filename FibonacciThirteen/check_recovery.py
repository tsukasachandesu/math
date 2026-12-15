"""Finite, exact checks of the triangular coefficient formulas in diagonal.md."""

from fractions import Fraction
from math import inf


def valuation(x):
    """The 5-adic valuation on rational numbers, normalized by v(5) = 1."""
    if not x:
        return inf
    numerator, denominator = x.numerator, x.denominator
    result = 0
    while numerator % 5 == 0:
        numerator //= 5
        result += 1
    while denominator % 5 == 0:
        denominator //= 5
        result -= 1
    return result


def multiply(left, right):
    """Multiply series truncated to the common length of the inputs."""
    length = len(left)
    result = [Fraction(0)] * length
    for i, x in enumerate(left):
        if x:
            for j in range(length - i):
                result[i + j] += x * right[j]
    return result


def check(degree, b):
    block = 5 ** (b + 1)
    length = (degree + 1) * block
    psi = [Fraction(0)] + [Fraction(-(5**b), i) for i in range(1, length)]
    powers = [[Fraction(1)] + [Fraction(0)] * (length - 1)]
    for _ in range(degree):
        powers.append(multiply(powers[-1], psi))

    # The diagonal coefficients reduce to (-1)^j when the power is j.
    for power, series in enumerate(powers):
        for k, entry in enumerate(series):
            j, remainder = divmod(k, block)
            assert valuation(entry) >= -j
            if remainder == 0:
                expected = (-1) ** power if power == j else 0
                assert valuation(5**j * entry - expected) >= 1

    # Include terms both below and above the first nonzero degree mod 5.
    # The high terms may extend past B and must disappear in the chosen row.
    examples = 0
    for s in sorted({0, 1, block // 2, block - 1}):
        for j in range(degree + 1):
            index = j * block + s
            coefficient = Fraction(0)
            for power, series in enumerate(powers):
                for m in range(index + 1):
                    weight = (2 * power + 3 * m) % 4 + 1
                    if m < s:
                        weight *= 5
                    coefficient += weight * series[index - m]
            expected = (-1) ** j * ((2 * j + 3 * s) % 4 + 1)
            assert valuation(5**j * coefficient - expected) >= 1
            examples += 1
    return length * (degree + 1), examples


if __name__ == "__main__":
    cases = [(1, 0), (6, 0), (4, 1), (2, 2)]
    counts = [check(degree, b) for degree, b in cases]
    print("Coefficients checked", sum(n for n, _ in counts))
    print("Single-row recovery examples checked", sum(n for _, n in counts))
