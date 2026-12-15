#!/usr/bin/env python3
"""Exact checks for selected finite calculations in FibonacciTwelve.md.
Python >=3.9, standard library only. No asymptotic conclusion is tested.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm, comb, isqrt
from functools import reduce

if not __debug__:
    raise SystemExit("Assertions are needed; run without -O.")


def v_p(m, p):
    m = abs(m)
    assert m
    s = 0
    while m % p == 0:
        m //= p
        s += 1
    return s


def certificate(n):
    """Compute the primitive vector in ker A for e=1 and test (19)."""
    f = [0, 1]
    for i in range(2, 2*n+1):
        f.append(f[-1]+f[-2])
    fact = [1]
    for i in range(1,2*n+1):
        fact.append(fact[-1]*f[i])
    c = []
    for k in range(n+1):
        x, rem = divmod(fact[2*n-k],fact[n-k]**2 * fact[k])
        assert rem == 0
        c.append((-1)**(k*(k+1)//2)*x)
    den = lcm(*f[1:n+1])
    den2 = lcm(*f[1:])
    wd = [0]+[den//v for v in f[1:n+1]]
    b = [sum(c[k]*wd[l-k] for k in range(l)) for l in range(n+1)]
    # Multiplying each coefficient equation by den2 is exact.
    weights = [0]+[den2//b0 for b0 in f[1:]]
    for l in range(n+1,2*n+1):
        assert sum(c[k]*weights[l-k] for k in range(n+1)) == 0
    assert abs(c[-1]) == 1
    if n % 3 == 0 and n//3 == (n//3 & -(n//3)):
        assert v_p(c[0],2) == 1
        assert [k for k in range(n+1) if c[k]%2] == [n]
    assert den%4 == 0
    assert [v%4 for v in b] == [0]*(n-1)+[2*int(n%3==1),2]
    vector = [-v//2 for v in b]+[v*(den//2) for v in c]
    content = reduce(gcd,vector)
    assert content%2 == 1
    x = [v//content for v in vector]
    assert sum(x[n%3:n+1:3])%2 == 1
    assert reduce(gcd,x) == 1
    norm = sum(abs(v) for v in x)
    # delta_2(c_{n mod 3,0,0})=1/norm by the rank-one formula.
    size = 2*(n+1)
    success = 2*size**3*norm < 1 << (n*n)
    return norm, success


def denominator_counts(e,w,u):
    """Sum the denominator bounds for all degree blocks in (25)."""
    total=0
    for m in range(max(w)+e*u):
        I = [i for i in range(e+1) if 0<=m-i*u<w[i]]
        J = [j for j in range(e+1) if 0<=m-j*u<max(w)]
        assert set(I) <= set(J)
        diff = sum(J[len(J)-len(I):])-sum(I)
        pairs = sum(i<j and j not in I for i in I for j in J)
        assert diff == pairs
        total += diff
    rhs = sum(max(0,w[i]-w[j]-(j-i)*u)
              for i,j in combinations(range(e+1),2))
    assert rhs == total


def check_cuts():
    # The second moment of the distances across a cut, Section 5.
    for d in range(2,70):
        for s in range(1,d):
            lhs=sum((i-j)**2 for i in range(s,d) for j in range(s))
            assert 3*lhs <= s*(d-s)*d*d


def multiply(a,b,L):
    c = [Q(0)]*L
    for i,x in enumerate(a[:L]):
        if not x:
            continue
        for j,y in enumerate(b[:L-i]):
            if y:
                c[i+j]+=x*y
    return c


def check_log_example(b):
    # (40) built by dividing w by log(1-u) after cancelling u.
    n=5**b
    L=4*b*n
    w = [Q((-1)**(i+1)*comb(n,i)) if 1<=i<=n else Q(0) for i in range(L+1)]
    ell = [Q(0)]+[-Q(1,i) for i in range(1,L+1)]
    coeff = []
    for i in range(L):
        c = (w[i+1]-sum(coeff[j]*ell[i+1-j] for j in range(i)))/ell[1]
        assert c.denominator%5 != 0
        coeff.append(c)
    assert multiply(coeff,ell,L) == w[:L]
    assert [i for i in range(L) if w[i]%5] == [n]


def check_scaled_bounds():
    # Sections 6.5 and 7. Check the logarithm norms and cutoffs exactly.
    for e in range(1,41):
        for b in range(6):
            B = 5**(b+1)
            rho0 = Q(1,4*B)
            rho = (1-Q(1,4*(e+2)))/B
            def minimum(eta):
                return min((b-a+eta*5**a,5**a) for a in range(b+6))
            assert minimum(rho0) == (-Q(3,4),B)
            assert minimum(rho) == (-Q(1,4*(e+2)),B)
            assert rho*(B-1) < 1
            assert -Q(3*e,4)+(rho-rho0)*(e+2)*B == Q(5,4)
            # Make the gap in (42) strict by taking J>=100.
            for D in (1,2,10):
                J = (e+2)*B + 2*isqrt((e+2)*B) + 10
                n = J*(e+1)*D**2
                K0 = J-1-isqrt(J-1)
                assert K0 >= (e+2)*B
                C = B
                while (e+2)*5*C <= K0:
                    C *= 5
                if J>=100:
                    assert n < 6*C*(e+1)*(e+2)*D**2
                assert n+e*J+K0 <= 2*n
                assert (e+1)*C*(e+2)*D**2 <= n


def unit_column(rows, low):
    """Equation (43) via elimination over Q, with minimal 5-adic pivots.

    Input: independent integer rows in the coordinates (z-1)^i y^j,
    and a list of column indices with i<B.  Returns (nu, success).
    """
    matrix = [list(map(Q,row)) for row in rows]
    if not matrix:
        raise ValueError("A nonempty row basis is required")
    active = set(range(len(matrix[0])))
    nu = 0
    def valuation(x):
        return v_p(x.numerator,5) - v_p(x.denominator,5)
    for i, row in enumerate(matrix):
        candidates = [(valuation(row[k]), k) for k in active if row[k]]
        if not candidates:
            raise ValueError("The rows are dependent")
        v, k = min(candidates)
        nu += v
        matrix[i] = [x/row[k] for x in row]
        active.remove(k)
        for h in range(len(matrix)):
            if h != i:
                a = matrix[h][k]
                matrix[h] = [x-a*y for x,y in zip(matrix[h],matrix[i])]
    assert all(valuation(a)>=0 for row in matrix for a in row if a)
    return nu, any(row[k] and valuation(row[k])==0
                   for row in matrix for k in low)


def check_unit_columns():
    from random import Random
    rng = Random(20261216)
    def determinant(a):
        if len(a)==1:
            return a[0][0]
        return sum((-1)**k*c*determinant([r[:k]+r[k+1:] for r in a[1:]])
                   for k,c in enumerate(a[0]))
    # Include success after saturation and failure with a nonzero column.
    assert unit_column([[25,0,0],[0,5,1]], [0]) == (2,True)
    assert unit_column([[25,0,0],[0,5,1]], [1]) == (2,False)
    for d in range(1,5):
        for _ in range(12):
            a = [[5**i * (int(i==j) if j<d else rng.randrange(-30,31))
                  for j in range(d+3)] for i in range(d)]
            for row in a:
                for j in range(d+3):
                    row[j] *= 5**rng.randrange(4)
            minors = {}
            for I in combinations(range(d+3),d):
                m = determinant([[row[i] for i in I] for row in a])
                if m:
                    minors[I] = v_p(m,5)
            v = min(minors.values())
            for k in range(d+3):
                ok = any(k in I and val==v for I,val in minors.items())
                assert unit_column(a, [k]) == (v,ok)


def check_binomial_rows():
    for u in (1,3,4,7,10):
        data=[(-1)**i*(i*i+2) for i in range(6*u+3)]
        rem=data[:]
        for s in range(5):
            q=[0]*max(0,len(rem)-u)
            for i in range(len(rem)-1,u-1,-1):
                q[i-u]=rem[i]
                rem[i-u]+=rem[i]
            rows=[sum(comb(i//u,s)*data[i] for i in range(k,len(data),u))
                  for k in range(u)]
            assert rem[:u]==rows
            rem=q


if __name__ == '__main__':
    check_binomial_rows()
    print("Section 1: binomial rows and monic division OK")
    assert (576*26**3)**80 < 2**1875
    table = [180,206,233,266,295,333,363,400,437,483,520]
    for n in list(range(6,65))+[96,192]:
        norm,ok=certificate(n)
        if n in [6,12,24,48,96,192]:
            print(f"Section 2: n={n:3d}, primitive L1 norm bits={norm.bit_length()}, (19)={ok}")
        if 14 <= n <= 24:
            b = table[n-14]
            assert b == norm.bit_length() and 16*(n+1)**3*2**b < 2**(n**2)
        assert ok == (n >= 14)
    print("Section 2: actual threshold and all bit lengths for n=14..24 OK")
    for e in range(1,9):
        for u in range(1,14):
            for w in ([19//(i+1) for i in range(e+1)],
                      [(7*i+3)%13 for i in range(e+1)],
                      [20]+[0]*e):
                denominator_counts(e,w,u)
    print("Section 3: 312 denominator profiles OK")
    check_cuts()
    print("Section 5: integer second-moment bounds OK")
    for b in (1,2):
        check_log_example(b)
    print("Section 6: truncated logarithm examples b=1,2 OK")
    check_scaled_bounds()
    print("Sections 6.5 and 7: weighted logarithm and cutoff bounds OK")
    check_unit_columns()
    print("Section 7: 5-adic pivot test vs exhaustive minors OK")
