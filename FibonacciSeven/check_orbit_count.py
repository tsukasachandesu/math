"""Finite checks for orbit_count.md, (2), over prime fields.

The rank tests illustrate the bound. They are not needed by the proof.
Only the Python 3 standard library is used.
"""
from itertools import product


def rank(rows, prime):
    """Row reduction modulo prime. The input is not changed."""
    a = [row[:] for row in rows]
    size = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(size, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[pivot], a[size] = a[size], a[pivot]
        inv = pow(a[size][col], -1, prime)
        for i in range(size + 1, len(a)):
            scale = (a[i][col] * inv) % prime
            if scale:
                a[i] = [(x - scale * y) % prime for x, y in zip(a[i], a[size])]
        size += 1
    return size


def harmonic_rows(r, j, prime, numerator):
    """Use xi = numerator/4 and H_0 = 0."""
    h = 0
    for k in range(3*r*j + j*j):
        yield [(pow(k, a, prime) * pow(h, b, prime)) % prime
               for a in range(r) for b in range(j)]
        h = (h + 4 * pow(4*k + numerator, -1, prime)) % prime


def check():
    cases = 0
    for r, j, prime, num in product(range(1, 9), range(1, 7),
                                    (127, 397, 1009), (1, 3, 5, 7)):
        if prime <= 4 * (3*r*j + j*j) + 7:
            continue
        got = rank(harmonic_rows(r, j, prime, num), prime)
        if got != r*j:
            raise ValueError((r, j, prime, num, got))
        cases += 1
    print(f"Full column rank in all {cases} harmonic examples.")


if __name__ == "__main__":
    check()
