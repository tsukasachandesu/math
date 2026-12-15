"""cubic_lift.md の共通倍率と全入力を有理数上で検算する。"""
from fractions import Fraction as F
from math import lcm, prod

from check_cubic_index import mul
from check_curve import K, pi5, r


def sequences(N):
    fib, lucas = [0, 1], [2, 1]
    for _ in range(N-1):
        fib.append(fib[-1]+fib[-2])
        lucas.append(lucas[-1]+lucas[-2])
    return fib, lucas


def odd_lcm(seq, bound):
    return lcm(*seq[1:bound+1:2])


def multipliers(fib, lucas, m):
    D = prod(odd_lcm(lucas, b) for b in (4*m+3, 4*m//3+3, 6*m//7+1))
    E = odd_lcm(fib, m-1)
    for j in range(1, m):
        odd = j // (j & -j)
        q, rem = divmod(fib[2*j], fib[odd])
        assert rem == 0
        E *= q
    assert prod(fib[2*j] for j in range(1, m)) % E == 0
    return D, E


def inverse(matrix):
    """積表示と独立にガウス消去で逆行列を計算。"""
    m = len(matrix)
    rows = [row+[F(i == j) for j in range(m)] for i, row in enumerate(matrix)]
    for j in range(m):
        i = next(i for i in range(j, m) if rows[i][j])
        rows[i], rows[j] = rows[j], rows[i]
        pivot = rows[j][j]
        rows[j] = [x/pivot for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j:
                rows[i] = [x-row[j]*y for x, y in zip(row, rows[j])]
    return [row[m:] for row in rows]


def blocks(fib, m, E):
    result = []
    for eps in (0, 1):
        T = range(m+eps, 3*m, 2)
        S = range(m)
        inv = inverse([[F(1, fib[k-v]) for v in S] for k in T])
        for v in S:
            num = prod(fib[b-v] for b in T)
            den = prod(fib[abs(a-v)] for a in S if a != v)
            for k, val in zip(T, inv[v]):
                right = F(prod(fib[k-a] for a in S if a != v), den)
                left = F(num, prod(fib[abs(b-k)] for b in T if b != k))
                assert right.denominator == 1 and abs(val) == left*right
                assert (E*val).denominator == 1
                for i in range(v+1, m):
                    if (i-k) % 2 == 0:
                        d = i-v
                        b = i+2*d*((m-i+2*d-1)//(2*d))
                        assert b in T and (b-v) % d == 0
                        assert (E*val/fib[d]).denominator == 1
        result.append((T, inv))
    return result


def series(fib, lucas, N):
    """Q_i は U_i,V_i と元の二重和から作り、Lucas 数による差分と照合。"""
    out = {}
    for i in (1, 2, 4):
        values = [F(0)]*N
        prev = K()
        a = F(0)
        for k in range(1, (N-1)//(2*i)+1):
            x = r**k
            L = pi5*(x*x if k % 2 else -x)/(1-x*x)
            term = 2*L+F(2, fib[2*k])
            val = term-prev if k % 2 else term
            if k == 1:
                val += pi5
            if k % 2:
                prev = term
                new = F(5*fib[k], lucas[k])
                assert val == new-a
                a = new
            else:
                assert val == 0
            assert val.b == 0
            values[2*i*k] = val.a
        out[i] = values
    return out


def lifted(n):
    m, N = n//4, 3*n
    fib, lucas = sequences(N+1)
    D, E = multipliers(fib, lucas, m)
    scale = 2*D*E
    Q = series(fib, lucas, N)
    prefix = mul(Q[1], Q[2])
    systems = blocks(fib, m, E)
    up, down = [F(0)]*N, [F(0)]*N
    for j in range(1, 3*m):
        up[4*j], down[4*j] = F(1, fib[j]), F((-1)**j, fib[j])
    max_sq = 0
    cache = {}
    for u in range(n-27):
        L = (n-u-20)//16+1
        cut = 8+16*L
        assert u+28 <= n and u+12+cut-16 <= n
        assert all((D*x).denominator == 1 for x in Q[4][:cut])
        if L not in cache:
            tail = [F(0)]*cut+Q[4][cut:]
            cache[L] = mul(prefix, tail)
        raw = [F(0)]*u+cache[L][:N-u]
        b = (u+14) % 4
        assert all((D*x).denominator == 1 and (i % 4 == b or not x)
                   for i, x in enumerate(raw))
        A, B, C = [F(0)]*N, [F(0)]*N, [F(0)]*N
        for T, inv in systems:
            for v, row in enumerate(inv):
                c = -sum(x*raw[4*k+b] for x, k in zip(row, T))
                A[4*v+b] += c/2
                B[4*v+b] += (-1)**(T.start-v)*c/2
        # z の元の添字で代入し、全 3n 行を再計算する。
        first, second = mul(A, up), mul(B, down)
        for j in range(N):
            residue = raw[j]+first[j]+second[j]
            if j < n:
                C[j] = -residue
            assert residue+C[j] == 0
        assert not any(A[n:]+B[n:]+C[n:])
        # 混合項は g 展開前の座標、他の全ての入力は単項式別に展開。
        coeffs = [scale]
        polys = {(): [F(0)]*u+[F(scale)]}
        for i in (1, 2, 4):
            nxt = {}
            for key, poly in polys.items():
                nxt[key+(f"M{i}",)] = poly
                diff = [x-y for x, y in zip(poly+[0]*(4*i), [0]*(4*i)+poly)]
                for name in ("U", "V"):
                    nxt[key+(f"{name}{i}",)] = diff
                if i == 4:
                    nxt[key] = mul(poly+[0]*(n+1-len(poly)),
                                   [-x for x in Q[4][:cut-15]]+[0]*(n+16-cut))
            polys = nxt
        g = polys.pop(("V1", "V2", "V4"))
        assert all(g[u+4*j] == scale*(-1)**j.bit_count() for j in range(8))
        assert all(x == 0 for j, x in enumerate(g) if (j-u) % 4)
        for row in polys.values():
            assert len(row) <= n+1
            coeffs.extend(row)
        coeffs.extend(scale*x for x in A[:n]+B[:n]+C[:n])
        assert all(x.denominator == 1 for x in coeffs)
        max_sq = max(max_sq, sum(x.numerator**2 for x in coeffs))
    print(f"n={n}, {n-27} lifts, multiplier {scale.bit_length()} bits, "
          f"max squared norm {max_sq.bit_length()} bits")
    return n-27


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assert を有効にして実行してください。")
    total = sum(lifted(n) for n in (28, 32, 36, 40, 48, 56, 64, 80))
    print(f"OK: {total} integral lifts, every target shift in each example.")
