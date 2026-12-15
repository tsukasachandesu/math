"""Check the direction table and finite Fourier ranks in full_lattice.md."""

from collections import Counter
from fractions import Fraction as Q


def basic(u, j):
    """Basic part of j*zeta*v_j at m=u*j, with 4|m."""
    zeta = 1j if u % 2 else (1 if u % 4 else -1)
    result = []
    for i in (1, 2, 4):
        if j % i:
            result.extend((0, 0, 0))
            continue
        k = j//i
        val = i*(zeta**(k % 4))
        o, e = (val, 0) if u*k % 2 else (0, val)
        b = 2*i if u % 4 == 2 and k % 2 else 0
        result.extend((o, e, b))
    return tuple(result)


def check_table():
    # The pair only depends on u,j modulo 128. All coordinates are Gaussian
    # integers of modulus <= 8, exactly represented by these complex numbers.
    directions = set()
    for u in range(1, 129):
        for j in range(1, 129):
            if (u*j) % 4 == 0:
                directions.add((basic(u, j), u*j//4 % 32))
    counts = Counter(row for row, _ in directions)
    assert counts == {
        (0, 1, 0, 0, -2, 0, 4j, 0, 0): 16,
        (0, 1, 0, 0, -2, 0, -4j, 0, 0): 16,
        (0, 1, 0, 0, 2, 4, 0, 0, 0): 16,
        (0, 1, 0, 0, 2, 0, 0, 4, 8): 8,
        (0, -1, 0, 0, 0, 0, 0, 0, 0): 32,
        (0, 1, 0, 0, -2, 0, 0, 0, 0): 16,
        (0, 1, 0, 0, 2, 0, 0, -4, 0): 16,
        (0, 1, 0, 0, 2, 0, 0, 4, 0): 8,
    }
    return len(directions)


def fourier_ranks():
    p = 97
    root = pow(5, 3, p)
    assert pow(root, 16, p) == p-1
    rows = {}
    ranks = []

    def insert(a, freq):
        # One row of the direction y_{a,R}, R=root^freq.
        v = {(min(a, b), max(a, b)):
             (pow(root, freq*b, p)*(1 if a < b else -1)) % p
             for b in range(32) if b != a}
        while v:
            i = min(v)
            if i not in rows:
                w = pow(v[i], -1, p)
                rows[i] = {j: (w*t) % p for j, t in v.items()}
                return
            w = v[i]
            for j, t in rows[i].items():
                x = (v.get(j, 0)-w*t) % p
                if x:
                    v[j] = x
                else:
                    v.pop(j, None)

    for a in range(32):
        for freq in range(1, 32):
            if a % 2 or freq % 2:
                insert(a, freq)
    ranks.append(len(rows))
    for a in range(0, 32, 2):
        for freq in range(2, 32, 2):
            if a % 4 or freq % 4:
                insert(a, freq)
    ranks.append(len(rows))
    insert(4, 0)
    ranks.append(len(rows))
    assert ranks == [468, 495, 496]
    return ranks


def bounds():
    a, h = Q("0.0506"), Q(1, 132000)
    t1, t2, t4 = Q("0.0779"), Q("0.035"), Q("0.00001")
    assert a/16*Q("0.17")*(Q("0.17")-2*t1) > h
    assert a/4*t1*(t1-2*t2) > h
    assert a/2*(Q("0.0174")**2-t4**2) > h
    w = Q("0.982")
    for r, t in [(4, w), (1, Q("0.93"))]:
        assert r*a*((3-t)**2/4-t**2) > 1201*h
    prev = 0
    for x, y in [(445, 121), (499, 159), (515, 170), (520, 173)]:
        t, ell = Q(x, 1000), Q(y, 1000)
        assert 2*prev <= t < Q("0.812")
        assert w-t > t-prev
        assert 2*a*((w-t)**2-(t-prev)**2) > 1201*h
        upper = min((w-ell)/2, t-ell)
        assert upper > ell and 2*a*(upper**2-ell**2) > 1201*h
        prev = ell


if __name__ == "__main__":
    bounds()
    print(f"Passed {check_table()} mixed directions, "
          f"Fourier ranks {fourier_ranks()}, and all scalar bounds.")
