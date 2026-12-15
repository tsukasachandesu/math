"""degree.md の定数の向きの検算。標準ライブラリの有理数演算のみ。"""
from fractions import Fraction as Q
from math import comb, factorial


def exp_lower(x, n=60):
    return sum(x**i / factorial(i) for i in range(n+1))


def log_interval(x, n=18):
    """x>1。2 arctanh(y) の正項級数を切り、残りを等比級数で抑える。"""
    y = (x-1)/(x+1)
    assert 0 < y < 1
    low = 2*sum(y**(2*i+1)/(2*i+1) for i in range(n))
    return low, low + 2*y**(2*n+1)/((2*n+1)*(1-y*y))


def atan_interval(x):
    sums = [sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n)) for n in (8, 9)]
    return sums[0], sums[1]


def main():
    ka, kb = Q(3039, 10000), Q(304, 1000)
    max_a, min_c = Q(7203, 100000), Q(7212, 1000)
    a, b = atan_interval(Q(1, 5))
    c, d = atan_interval(Q(1, 239))
    assert ka < 3/(16*b-4*c)**2 < 3/(16*a-4*d)**2 < kb
    phi_low = Q(1618033, 1000000)
    assert phi_low**2 < phi_low + 1
    log2, upper = log_interval(Q(2))
    assert log2 > Q(693, 1000)
    assert upper/(20*log_interval(phi_low)[0]) < max_a
    assert 6*sum(1/Q(n**3) for n in range(1, 121)) > min_c
    assert ka*(Q(16, 45)-Q(6, 100)) > Q(898, 10000) > max_a
    assert 9*ka/max_a > 37
    assert log_interval(Q(38), 80)[0] > Q(7, 2)
    moments = [sum(comb(4, i)*factorial(i+j) for i in range(5)) for j in range(4)]
    assert moments == [65, 261, 1370, 8742]
    assert 65 + 261/(2*log2) < 254
    assert 65 + Q(261, 16) + Q(1370, 16**2) + Q(8742, 16**2)/(2*log2) < 112
    for t, tz, goal in [(Q(7, 2), 254, 13), (Q(13), 254, Q(162, 10)),
                        (Q(16), 112, Q(164, 10))]:
        r = 1/exp_lower(t)
        q = (t*t+4*t+5)*r
        assert q < min_c
        square = 9*ka*min_c/max_a*(1-r)*(1-q/min_c)**2-kb*tz/min_c
        assert square > goal**2
        print(f"t >= {t}, tZ < {tz} implies t/D > {goal}")
    assert exp_lower(Q(164, 10), 100) > 13256519
    print("degree constants and extra vanishing bounds OK")


if __name__ == "__main__":
    main()
