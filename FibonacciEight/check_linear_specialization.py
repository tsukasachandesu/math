"""linear_specialization.md の有限体上の一行の補正と、二つの対数級数。"""
from fractions import Fraction as F
from math import comb, isqrt

from check_cubic_index import mod, mul
from check_cubic_lift import sequences


def rank(columns, p):
    pivots = {}
    for col in columns:
        row = [x % p for x in col]
        for j in range(len(row)):
            if row[j]:
                if j in pivots:
                    row = [(x-row[j]*y) % p for x, y in zip(row, pivots[j])]
                else:
                    scale = pow(row[j], -1, p)
                    pivots[j] = [x*scale % p for x in row]
                    break
    return len(pivots)


def two_logs(Q, u, p):
    first, second = [0]*Q, [0]*Q
    for j in range(1, Q):
        first[j] = pow(j, -1, p)
        if 2*j < Q:
            second[2*j] = first[j]*pow(u, j, p) % p
    return first, second


def column_rank(p, Q, s, u):
    assert 1 < Q < p and Q <= 3*s+2
    first, second = two_logs(Q, u, p)
    powers = [first, mul(first, first)]
    powers.append(mul(powers[1], first))
    extra = [second, mul(first, second), mul(powers[1], second)]

    def shifts(terms):
        return [([0]*j+t)[:Q] for t in terms for j in range(s)]

    W = shifts(powers)
    assert rank(W, p) == min(3*s, Q-1)
    assert rank(W+shifts(extra), p) == Q-1
    return int(Q == 3*s+2)


def fib_case(n, p):
    fib, _ = sequences(3*n+1)
    d = next(j for j in range(1, 3*n+1) if fib[j] % p == 0)
    assert 16*n < d*d and d <= n
    power = p
    while fib[d] % (power*p) == 0:
        power *= p
    t_d = pow(fib[d+1], -1, p)
    c = mod(F(power, fib[d]), p)*fib[d+1] % p
    u = pow(t_d, -1, p)
    Q = (3*n+d-1)//d
    first, second = two_logs(Q, u, p)
    for k in range(1, 3*n):
        j, b = divmod(k, d)
        for i, logs in [(1, first), (2, second)]:
            val = mod(F(power, fib[k//i]), p) if k % i == 0 else 0
            assert val == (0 if b else c*logs[j]*pow(t_d, j, p) % p)
    missing = 0
    for b in range(d):
        s = len(range(b, n+1, d))
        Q = len(range(b, 3*n, d))
        missing += column_rank(p, Q, s, u)
    return d, missing


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    m = comb(16, 2)
    assert comb(m+3, 3) == 302621
    assert F(comb(m+3, 3)-6, 16) > F(9*16**3, 2)
    assert F(23, 100) < 1/(4+F(3, 16))
    tested = 0
    for p in (7, 11, 13, 17, 23, 31, 43):
        assert all(p % a for a in range(2, isqrt(p)+1))
        for s in range(1, (p-3)//3+1):
            for u in range(1, p):
                tested += column_rank(p, 3*s+2, s, u)
    real = 0
    extra = 0
    for n, p in [(32, 23), (32, 53), (80, 73), (80, 2161), (80, 2789),
                 (84, 97), (120, 269), (136, 97), (240, 269)]:
        d, missing = fib_case(n, p)
        print(f"n={n}, prime={p}, d={d}, extra row needed in {missing} classes")
        real += d
        extra += missing
    assert extra
    print(f"OK: {tested} deficient log blocks, {real} Fibonacci residue classes "
          f"({extra} deficient before adding U_2).")
