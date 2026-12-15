"""local.md の形式級数の恒等式と数値定数を有理数演算で検算する。"""

from fractions import Fraction
from math import comb, factorial


# Q[z,v]/(z^W,v^m) の元を (z 次数, v 次数) から係数への辞書で表す。
ONE = {(0, 0): Fraction(1)}


def add(left, right, factor=1):
    result = left.copy()
    for key, value in right.items():
        result[key] = result.get(key, 0) + factor * value
    return {key: value for key, value in result.items() if value}


def multiply(left, right, width, order):
    result = {}
    for (i, j), value in left.items():
        for (k, ell), other in right.items():
            if i + k < width and j + ell < order:
                key = (i + k, j + ell)
                result[key] = result.get(key, 0) + value * other
    return {key: value for key, value in result.items() if value}


def check_quotient(width, h, order):
    def product(left, right):
        return multiply(left, right, width, order)

    def power(base, exponent):
        result = ONE
        while exponent:
            if exponent % 2:
                result = product(result, base)
            base = product(base, base)
            exponent //= 2
        return result

    # z を t z に取り直し、x = 1-z, u = h log(1-z) + v とする。
    x = add(ONE, {(1, 0): Fraction(-1)})
    u = {(k, 0): Fraction(-h, k) for k in range(1, width)}
    u[0, 1] = Fraction(1)

    def exponential(sign):
        # u は冪零なので指数級数を誤差なしで計算できる。
        result = ONE
        term = ONE
        for k in range(1, width + order - 1):
            term = product(term, u)
            result = add(result, term, Fraction(sign**k, factorial(k)))
        return result

    xh = power(x, h)
    exp_u = exponential(1)
    exp_minus_u = exponential(-1)
    exp_v = {(0, k): Fraction(1, factorial(k)) for k in range(order)}
    assert exp_u == product(xh, exp_v)
    assert product(exp_u, exp_minus_u) == ONE
    difference = add(xh, exp_u, -1)
    assert power(difference, order) == {}
    assert power(add(ONE, product(xh, exp_minus_u), -1), order) == {}

    # x^i u^j の置換が u 次数で切る前には同じ剰余を与える。
    count = 0
    for i in range(width):
        q, r = divmod(i, h)
        compressed = {}
        for ell in range(min(q, order - 1) + 1):
            term = product(power(difference, ell), power(exp_u, q - ell))
            compressed = add(compressed, term, comb(q, ell))
        compressed = product(power(x, r), compressed)
        for j in range(order):
            uj = power(u, j)
            assert product(compressed, uj) == product(power(x, i), uj)
            count += 1
    return count


def check_bounds():
    # 5^(1/4) < 3/2 より 50^m τ < (75 (75/255)^255)^m < 1。
    assert 5 < Fraction(3, 2) ** 4
    assert 75 * Fraction(75, 255) ** 255 < 1
    # T ≥ 24 では exp(T)>8、m ≤ (9/8)exp(T) なので 512m < e。
    assert 1 + 24 > 8
    assert 512 * Fraction(9, 8) == 24**2


def main():
    examples = [(13, 5, 2), (22, 5, 3), (31, 5, 4), (27, 1, 3), (32, 25, 2)]
    count = sum(check_quotient(*example) for example in examples)
    check_bounds()
    print(f"商環での単項式の置換 {count} 件と指数級数の恒等式を確認")
    print("級数の切断誤差と次数に使う定数の不等式を確認")


if __name__ == "__main__":
    main()
