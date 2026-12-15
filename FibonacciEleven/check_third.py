"""Exact upper and lower interval bounds, including the first untested slot."""

from fractions import Fraction as F
from math import isqrt

ALPHA = F("0.0506")
H = F(1, 132000)
ONE = F("1.001")
GRID = 10**6


def next_index(group, i):
    if group == 0 and i % 4 == 2:
        return i + 2
    return i + 1


def rate(group, i, sharpen):
    if group == 0:
        if sharpen and i in (25, 29):
            return F(1, 4)
        return F(1, 8)
    return F(1, 32 if group == 2 else 16)


def certificate(group, start, target=ONE, sharpen=False):
    """Produce (index, order, lower, upper, mass multiplier) for each test."""
    upper = (3 - target) / start
    i = start
    w = target
    rows = []
    while w > 0:
        m = rate(group, i, sharpen)
        square = upper**2 - H / (m * ALPHA)
        if square <= 0:
            raise ValueError(f"Insufficient width at {i}")
        lower = F(isqrt(int(GRID**2 * square)) - 1, GRID)
        j = next_index(group, i)
        lower = min(lower, w / (j - i))
        rows.append((i, w, lower, upper, m))
        w -= (j - i) * lower
        upper = lower
        i = j
    return rows


def verify(group, start, rows, target=ONE):
    assert rows and rows[0][:2] == (start, target)
    tail = next_index(group, rows[-1][0])
    geometry = [(i, w) for i, w, *_ in rows] + [(tail, F(0))]
    for a, (i, w, lower, upper, m) in enumerate(rows):
        assert w > 0 and 0 < lower < upper and i * upper + w <= 3
        assert m * ALPHA * (upper**2 - lower**2) > H
        assert m <= rate(group, i, start == 18)
        assert geometry[a + 1][0] == next_index(group, i)
        assert group != 0 or i % 4 != 3
        for j, v in geometry:
            if i < j:
                assert i * lower + w <= j * lower + v
            if i > j:
                assert i * upper + w <= j * upper + v
    # The last comparison includes the earliest exponent beyond the table.
    assert rows[-1][1] == (tail - rows[-1][0]) * rows[-1][2]
    return tail


def all_cases():
    total = 0
    for group, last in [(0, 18), (1, 12), (2, 10), (3, 12)]:
        for start in range(3, last + 1):
            if group == 0 and start % 4 == 3:
                continue
            rows = certificate(group, start, sharpen=start == 18)
            tail = verify(group, start, rows)
            total += len(rows)
            if start == last:
                print(
                    f"group {group}, start {start}, last test {rows[-1][0]}, tail {tail}"
                )
    return total


if __name__ == "__main__":
    print(f"Verified {all_cases()} open intervals.")
