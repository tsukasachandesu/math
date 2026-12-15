#!/usr/bin/env python3
"""Exact finite checks for FibonacciEleven.md. Requires Python >= 3.9 only.
The estimates involving n -> infinity and existence of short vectors are NOT tested.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt

if not __debug__:
    raise SystemExit("Run without -O: this file uses assertions.")

h, alpha = Q(1, 132000), Q("0.0506")


def mass(weight, lo, hi, cost=h):
    """Return the mass in units of h. Check a strict inequality in Q."""
    lo, hi = Q(lo), Q(hi)
    assert 0 <= lo < hi
    m = Q(weight) * alpha * (hi**2 - lo**2)
    assert m > cost, (weight, lo, hi, m, cost)
    return m / h


def linear_bounds():
    assert Q(1, 2) / Q(22, 7)**2 > alpha
    assert Q(1, 2) / Q("3.14")**2 < Q(".051")
    l, m, r = map(Q, (".063", ".102", ".160"))
    s, t = m-l, (r-m)/2
    assert s == Q(".039") and t == Q(".029")
    assert 0 < t < s < l and m-l >= (r-m)/2
    # For i=1,2,4, all other indices lie strictly above the chosen
    # leading coefficient on the OPEN interval. Check affine endpoints.
    losses = {1:l, 2:m, 3:l, 4:r, 5:r}
    for i, a, b, weight in [(1,s,l,"1/16"), (2,t,s,"1/4"), (4,0,t,"1/2")]:
        assert i*b <= losses[i]
        for j in losses:
            if i != j:
                assert all((j-i)*d >= losses[j]-losses[i] for d in (a,b))
        mass(weight, a, b)
    assert 4 + 32*31 + 128 == 1124
    assert 4 + 8*8 + 128 == 196
    assert (4 + 1 + Q(1,2) + 1 + 2 + 4 + 8 + 32)*Q(".051") == Q("2.6775")
    print("Section 2: linear losses and denominator constants OK")


def sqrt_interval(x):
    scale = 10**12
    k = isqrt((x.numerator * scale**2) // x.denominator)
    a, b = Q(k, scale), Q(k+1, scale)
    assert a*a <= x < b*b
    return a, b


def cubic_bounds():
    last = {"1/8": 2, "1/16": 2}
    for r, a, m, t, eps, cap, b in [
        ("1/8", 3,25,".035",  "0",  "2.987",13),
        ("1/8",14,27,".035",  "0",  "2.984",15),
        ("1/8",16,27,".0347", ".88","2.997",16),
        ("1/16",3,19,".049",  ".7", "2.948",10),
        ("1/16",11,21,".049", ".3", "2.976",12)]:
        assert a == last[r]+1
        last[r] = b
        t, eps = Q(t), Q(eps)
        assert Q(r)*alpha*t*t > h
        sq = {j:t*t*(m+1-j+eps) for j in range(a,m+2)}
        s = {j:sqrt_interval(sq[j]) for j in sq}
        def L(j, side):
            return sum((s[k][side] for k in range(j+1,m+2)), Q(0))
        for j in range(a,m+1):
            assert sq[j]-sq[j+1] == t*t
            assert j*s[j][1]+L(j,1) < Q(cap) < 3
            # L_j must include only indices j+1 through m+1.
            assert L(j,1) <= (m+1-j)*s[j+1][1]
        assert L(m,0) == s[m+1][0] and L(b,0) > 1
        print(f"Section 3: {r}, T{a}..T{b}, L_{b} > 1, approx. {float(L(b,0)):.6f}")
    assert last == {"1/8":16, "1/16":12}


def simultaneous():
    # Check the two endpoints for the chosen term, the previous
    # or following term, and the first uncontrolled shift.
    for j,x,y,r1,r2,cost1,ratios in [
        (2,"1.20",".50",4,2,1125,(0,0)),
        (3,"1.066",".493",2,2,1125,("1165.73","1139.20")),
        (3,"1.120",".520",2,2,197,("436.96","1196.91"))]:
        x, y = Q(x), Q(y)
        s, t = x-y, (3-x)/j
        assert x <= 2*s and (j+1)*s+y <= 3
        assert mass(r1,s,t,cost1*h) > Q(ratios[0])
        assert mass(r2,y,s,1125*h) > Q(ratios[1])
    for x,loss in [("1.20",".160"),("1.066",".063"),("1.120",".102")]:
        assert Q(x)-Q(loss) > 1
    assert 1+4*Q(".020") < Q("1.120")
    mass("1/2",".001",".020")
    print("Section 4: all three simultaneous comparisons and final interval OK")


def mixed():
    lower = {"A":{4:0, 5:0}, "B":{2:0, 3:0}}
    for group,j,x in [("A",4,".541"), ("A",5,".024"), ("A",4,".560"),
                      ("A",5,".025"), ("A",4,".561"), ("B",2,".930"),
                      ("B",3,".030"), ("B",2,".962")]:
        table, x = lower[group], Q(x)
        if j % 2 == 0:
            lo, hi = x-table[j+1], (3-x)/j
            assert x <= 2*lo and x-lo == table[j+1]
            weight = 2 if group == "A" else 1
            cost = 1125*h
        else:
            lo, hi = x, table[j-1]-x
            assert j*hi+x < 3 and hi+x == table[j-1]
            weight = Q(1,8) if group == "A" else Q(1,16)
            cost = h + Q("2.6775")*x*x
        assert x > table[j] and j*hi+x <= 3
        # At an interior point the highest cubic index is <= 5.
        assert x <= (6-j)*lo
        mass(weight,lo,hi,cost)
        table[j] = x
    k = Q(".009")
    for group, j, weight in [("A",5,1),("B",3,4)]:
        mass(weight,k,lower[group][j]-k)
    assert Q(".161")-Q(".160") > Q(2,4224000)
    count = 32+16+16+16*(1+2+4+8)+32*16
    assert count == 816
    x, y = Q(".616"), Q(".170")
    cost = h+Q("2.6775")*(x*x+(x/7)**2)+5*count*h
    assert mass(4,x,3-x,cost)*h == Q("1.0735296")
    mass(1,y,x-y,1125*h)
    assert [y-Q(d) for d in (".063",".102",".160")] == list(map(Q,(".107",".068",".010")))
    print("Section 5: eight intervals, mixed derivatives, quadratic denominators OK")


# Gaussian rationals are pairs. A linear form is a dict from a letter
# to a pair, and a real quadratic form maps sorted pairs of letters to Q.
def term(x=0, y=0):
    return Q(x), Q(y)


def real(**args):
    return {s:term(a) for s,a in args.items()}


def add(row, key, a):
    value = row.get(key,0)+a
    if value:
        row[key] = value
    else:
        row.pop(key,None)


def product(f,g):
    re, im = {}, {}
    for i,(a,b) in f.items():
        for j,(c,d) in g.items():
            pair = tuple(sorted((i,j)))
            add(re,pair,a*c-b*d)
            add(im,pair,a*d+b*c)
    return re, im


def square_coeff(v,j):
    rows = [{},{}]
    for k in range(1,j):
        for row, part in zip(rows,product(v[k],v[j-k])):
            for key, x in part.items():
                add(row,key,x)
    return rows


def eliminate(row,basis):
    row = row.copy()
    while row:
        i = min(row)
        if i not in basis:
            break
        scale = row[i]
        for key,x in basis[i].items():
            add(row,key,-scale*x)
    return row


def verify_pairs(rows,targets):
    basis = {}
    for row in rows:
        v = eliminate(row,basis)
        if v:
            pivot = min(v)
            basis[pivot] = {key:x/v[pivot] for key,x in v.items()}
    for f,g in combinations(targets,2):
        for row in product(f,g):
            assert not eliminate(row,basis), (f,g)
    return len(basis)


def directions():
    # (9) in the underlying coordinate basis.
    E = dict(e2=Q(1,2),e1=-Q(1,4),y1=-Q(1,128))
    F = dict(e4=Q(1,2),e2=-Q(1,4),e1=-Q(1,8),y2=-Q(1,256))
    I = dict(h2=1,e1=Q(1,2),y1=Q(1,64))
    J = dict(h4=1,e2=Q(1,2),e1=Q(1,4),y2=Q(1,128))
    for x,y,k in [(E,I,'2'),(F,J,'4')]:
        v = y.copy()
        for key,t in x.items():
            add(v,key,2*t)
        assert v == {'e'+k:1,'h'+k:1}
    # Odd rank series and its variant at residue 3d.
    odd = {j:real(a=Q((-1)**((j-1)//2),j)) for j in range(1,14,2)}
    odd.update({2:{'b':term(1),'q':term(0,1)},
                4:{'c':term(1),'E':term(0,1)},
                6:{'b':term('-1/3'),'q':term(0,'1/3')},
                8:{'F':term(0,1)},
                10:{'b':term('1/5'),'q':term(0,'1/5')},
                12:{'c':term('-1/3'),'G':term(0,'1/3')}})
    other = odd.copy()
    other[4] = {'c':term(1),'G':term(0,1)}
    rows = [row for j in (2,3,4,5,6,8,9,10,12,14)
            for row in square_coeff(odd,j)] + square_coeff(other,6)
    targets = [real(a=-2,q=2), real(b=-2,E=2), real(c=-2,F=2)]
    rank1 = verify_pairs(rows,targets)
    even = {1:real(H=1),2:real(I=1),3:real(H="1/3"),4:real(J=1),5:real(H="1/5")}
    assert square_coeff(even,6)[0] == {('H','H'):Q(23,45), ('I','J'):2}
    rows = [row for j in (2,3,5,6) for row in square_coeff(even,j)]
    rank2 = verify_pairs(rows,[real(H=1),real(I=1),real(J=1)])
    print(f"Section 6: cancellation and six exact row-span tests OK, ranks {rank1}, {rank2}")
    assert 8*Q(5,2) == 20 and 2+2+4 == 8
    assert 8*Q(5,2)**2 == 50 and 1+4+8 == 13
    assert 8*2 == 16 and 8*2*2*2 == 64
    print("Section 7: two leading terms and order-six coefficients OK")


def resultant():
    eps = Q(".01")
    assert 280*120 == 33600
    assert Q(560,3)-1-(3+eps)>181
    assert 181-(10+eps)>170
    assert (36+2*eps)*Q("5.01")<181 and (32+2*eps)*Q("5.01")<170
    print("Section 8: strict resultant inequalities OK")


def period():
    # Compare the closed formula modulo (z^u-1)^b with repeated monic division.
    for u in [1,4,7,8,12]:
        p = [(-1)**i*(i*i+5*i+3) for i in range(6*u+2)]
        old = p[:]
        for j in range(5):
            quotient = [0]*max(0,len(p)-u)
            for i in range(len(p)-1,u-1,-1):
                quotient[i-u] = p[i]
                p[i-u] += p[i]
            rem = (p+[0]*u)[:u]
            assert rem == [sum(comb(i//u,j)*old[i] for i in range(k,len(old),u))
                           for k in range(u)]
            p = quotient
    print("Section 9: period coefficient formula on sample polynomials OK")


def generalized_binomial(i,k):
    return comb(i,k) if i >= 0 else (-1)**k * comb(k-1-i,k)


def primitive():
    # For g=X^m and z=1+X, compare the differentiated sum, including m<0.
    for m in range(-12,13):
        for k in range(1,15):
            lhs, rhs = {}, {}
            for i in range(k):
                c = (-1)**(k-1-i)*generalized_binomial(m,i)
                for j in range(i+1):
                    r = m-i+j
                    add(lhs,r-1,c*comb(i,j)*r)
            for j in range(k):
                add(rhs,m-k+j,k*generalized_binomial(m,k)*comb(k-1,j))
            assert lhs == rhs
    print("Section 10: primitive identity on Laurent monomials OK")


def residue_check(p):
    # F_p if t^2+t-1 splits; a quadratic field otherwise. Pairs denote a+b*t.
    roots = [a for a in range(p) if (a*a+a-1)%p == 0]
    t = (roots[0],0) if roots else (0,1)
    zero, one = (0,0), (1,0)
    def plus(x,y):
        return (x[0]+y[0])%p, (x[1]+y[1])%p
    def minus(x):
        return -x[0]%p, -x[1]%p
    def times(x,y):
        a,b = x
        c,d = y
        return (a*c+b*d)%p, (a*d+b*c-b*d)%p
    def power(x,n):
        z = one
        while n:
            if n%2:
                z = times(z,x)
            x,n = times(x,x), n//2
        return z
    q = minus(times(t,t))
    u = next(i for i in range(1,p*p) if power(q,i) == one)
    if p == 5:
        assert u == 1
    else:
        a,b = 0,1
        for j in range(1,u+1):
            a,b = b,(a+b)%p
            assert (a == 0) == (j == u)
    for l in range(1,u+1):
        a = power(q,l)
        fractions = []
        for i in range(u):
            r = times(t,power(q,i))
            den = plus(one,minus(times(r,a)))
            if den != zero:
                fractions.append(times(r,power(den,p*p-2)))
        assert (u-len(fractions)) == int(power(t,u) == one)
        if len(fractions)==u:
            for j in range(4):
                c = zero
                for x in fractions:
                    c = plus(c,minus(power(x,p**j)))
                assert c != zero
    return u, 'pole' if power(t,u) == one else 'regular'


if __name__ == '__main__':
    linear_bounds()
    cubic_bounds()
    simultaneous()
    mixed()
    directions()
    resultant()
    period()

    primitive()
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43):
        u, kind = residue_check(p)
        print(f"Section 10: p={p}, order={u}, {kind} OK")
