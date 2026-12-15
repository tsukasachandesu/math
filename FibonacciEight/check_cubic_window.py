"""cubic_window.md の有限部分を整数と Q(√5) で検算する。"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod

from check_curve import K, pi5, r


@cache
def power(n):
    return r**n


def grouped(p, nu):
    """元の h_ab を束ね、(W4) の置換と二つの境界項を別に計算する。"""
    classes = range(2, p+1, 2)
    groups = {}
    for a, b in product(classes, repeat=2):
        A, B = (a-1) % nu+1, (b-1) % nu+1
        if A < B:
            groups.setdefault((A, B, (a+b) % p), []).append((a, b))
    assert len(groups) == (p//nu)*comb(nu//2, 2)
    assert all(len(g) == p//nu for g in groups.values())

    # 辞書の k は z^(2k) の係数。3 周分で移動、折り返し、符号を調べる。
    rows = {}
    for key, pairs in groups.items():
        row = {}
        for a, b in pairs:
            for u, v, sign in ((a, b, 1), (b, a, -1)):
                for k in range(u, 3*p+1, p):
                    assert k not in row
                    row[k] = sign*pi5*power(v*k)/(1-power(p*k))
        rows[key] = row
    for (A, B, s), row in rows.items():
        new = (s+nu) % p
        rhs = rows[A, B, new].copy()
        for b, sign in ((B, -1), (A, 1)):
            for k in range((new-b-1) % p+1, 3*p+1, p):
                rhs[k] = rhs.get(k, K()) + sign*pi5*power(b*k)
        assert {k: x*power(nu*k) for k, x in row.items()} == rhs
    return len(groups)


def factors(p, nu):
    """1-r^a z^b を (a,b) で表す。各因子が (W5) のいずれかを割る。"""
    packed = {(j*p, 2*p) for j in range(2, nu+1, 2)}
    packed.update((2*j, 16) for j in range(1, 4*nu+1) if j % 8)
    assert sum(b for a, b in packed) == nu*(p+56)
    for i in (1, 2, 4):
        needed = [(2*j, 4*i) for j in range(1, nu*i+1)]
        needed.extend((2*j+1, 2*i) for j in range(nu*i//2))
        for a, b in needed:
            assert any(d % b == 0 and c*b == d*a for c, d in packed)


def denominators(p, limit):
    """§6 の行別分母を実際の整数の積で検査する。低次へのシフトも許す。"""
    fib = [0, 1]
    for _ in range(max(limit, 2*p*(limit//4))):
        fib.append(fib[-1]+fib[-2])
    row = [1]
    for k in range(1, limit+1):
        row.append(row[-1]*fib[k]*(fib[p*k//2] if k % 4 == 0 else 1))
    terms = [(j, fib[j]) for j in range(1, limit+1)]
    terms += [(4*j, fib[2*p*j]) for j in range(1, limit//4+1)]
    for tpl in combinations_with_replacement([(0, 1)]+terms, 3):
        k = sum(t[0] for t in tpl)
        if k <= limit:
            assert row[k] % prod(t[1] for t in tpl) == 0


def polynomial(roots, lc=1):
    co = [lc]
    for root in roots:
        co = [b-root*a for a, b in zip(co+[0], [0]+co)]
    return co


def sylvester_terms():
    """両式とも昇べき順。3+3 行の非零項における X,Y の次数の和を検査。"""
    for perm in permutations(range(6)):
        k = tuple(c-i % 3 for i, c in enumerate(perm))
        if all(0 <= j <= 3 for j in k):
            assert sum(3-j for j in k) == 9
            parity = sum(i > j for i, j in combinations(perm, 2))
            # 係数の昇べき順に合わせて列順、各組の行順を反転した分を戻す。
            yield (-1)**(parity+1), k


def resultants():
    terms = list(sylvester_terms())
    assert terms
    roots = list(combinations_with_replacement((-2, 0, 1), 3))
    orders = set()
    for a, b in product(roots, repeat=2):
        left = polynomial(a, 2)
        expected = polynomial([y-x for x, y in product(a, b)], (2*(-3))**3)
        v = sum(x == y for x, y in product(a, b))
        orders.add(v)
        assert expected[v] and not any(expected[:v])
        if a == b:
            assert v >= 3
        # Y の次数が 9 以下なので、10 点の一致で全係数が一致する。
        for shift in range(-5, 5):
            right = polynomial([y-shift for y in b], -3)
            det = sum(sign*prod(left[j] for j in k[:3])*prod(right[j] for j in k[3:])
                      for sign, k in terms)
            assert det == sum(c*shift**j for j, c in enumerate(expected))
    assert {0, 1, 3, 5, 9} <= orders
    return len(roots)**2


def constants():
    assert F(1, 550) + F(3, 4*550**2) < F(1, 540)
    assert 540*(F(2, 3)-F(1, 1100)) > 359
    assert 2*3*(20-2*3) == 84
    assert 359-1-84//2 == 316 > 3*20*(1+F(17, 4)) == 315
    for p, nu in [(64, 64), (112, 112), (128, 64), (10**8, 4)]:
        m = (p//nu)*comb(nu//2, 2)
        R = comb(m+12, 3)-10
        h, delta = F(1, 1100*(p+56)), F(1, 275*nu*(p+56))
        assert (R-6)*h/2 > 9+F(9*p, 8)
        assert delta*delta < h
        if p == 64:
            assert (R, h, delta) == (21720546, F(1, 132000), F(1, 2112000))
            assert delta*(h-delta*delta/3) > F(3587, 10**15)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    count = sum(grouped(p, nu) for p, nu in [(8, 4), (8, 8), (16, 4), (16, 8), (24, 12)])
    for p in range(8, 129, 8):
        for nu in range(4, p+1, 4):
            if p % nu == 0:
                factors(p, nu)
    for p in (8, 24, 64):
        denominators(p, 36)
    pairs = resultants()
    constants()
    print(f"OK: {count} grouped shifts, pole factors, row denominators, "
          f"{pairs} cubic pairs and height constants.")
