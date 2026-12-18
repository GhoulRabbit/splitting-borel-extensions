"""Exact regression tests for the formulas in Sections 1, 3 and 4.
No finite truncation tests the assertion of nonsplitting or a Borel rank.
Run with Python 3.11 or newer and assertions enabled.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json


def dyadic(x, add, defect):
    """Sum the eventually periodic dyadic series exactly, including preperiod."""
    seen, values = {}, []
    while x not in seen:
        seen[x] = len(values)
        values.append(defect(x, x))
        x = add(x, x)
    start = seen[x]
    length = len(values) - start
    weighted = [Q(v, 2**(j + 1)) for j, v in enumerate(values)]
    answer = sum(weighted[:start]) + sum(weighted[start:]) / (1 - Q(1, 2**length))
    return answer, start, length


def finite_groups():
    pairs = triples = points = 0
    periods = set()
    for m, n in [(2, 2), (2, 3), (4, 4), (5, 3), (3, 7), (4, 5), (2, 11), (8, 3)]:
        group = list(product(range(m), range(n)))

        def add(x, y):
            return ((x[0] + y[0]) % m, (x[1] + y[1]) % n)

        for shift in (0, 1, -3):
            def change(x):
                a, b = x
                return shift * (a*b + a*a - 2*b**3)

            @cache
            def defect(x, y):
                carry1 = (x[0] + y[0]) // m
                carry2 = (x[1] + y[1]) // n
                return 3*carry1 - 2*carry2 + change(x) + change(y) - change(add(x, y))

            def independent(x):
                return Q(3*x[0], m) - Q(2*x[1], n) + change(x)

            for x in group:
                value, pre, per = dyadic(x, add, defect)
                periods.add((pre, per))
                assert value == independent(x)
                assert value == Q(sum(defect(x, y) for y in group), len(group))
                points += 1
            for x, y in product(group, repeat=2):
                pairs += 1
                assert defect(x, y) == defect(y, x)
                assert defect(x, y) == independent(x)+independent(y)-independent(add(x, y))
                for z in group:
                    triples += 1
                    assert defect(x,y)+defect(add(x,y),z) == defect(y,z)+defect(x,add(y,z))
    return dict(groups=8, defects=24, points=points, pairs=pairs, triples=triples,
                doubling_shapes=[list(s) for s in sorted(periods)])


def truncations():
    """Check finitely many projections at every possible cutoff.
    For w_i(k)=k**(-i), truncating l*w_i at N=l**2*4**i gives
    sum_{k>N} k**(2*i-2) * l**2 * k**(-2*i) <= l**2/N by integration.
    At l=0 the error vanishes. Work with numerators after clearing k**i.
    """
    comparisons = boundaries = 0
    for i in range(1, 9):
        def length(l):
            return l*l*4**i

        def approx(l, k):
            return l if k <= length(l) else 0

        def primitive(level, l, k):
            return (l if i >= level else 0) - approx(l, k)

        for x, y in product(range(-5, 6), repeat=2):
            cuts = {1}
            for l in (x, y, x+y):
                if l:
                    assert Q(l*l, length(l)) <= Q(1,4**i)
                    cuts.update([length(l), length(l)+1])
            for k in sorted(cuts):
                boundaries += 1
                defect = approx(x+y,k)-approx(x,k)-approx(y,k)
                for n in range(1, 10):
                    assert primitive(n,x,k)+primitive(n,y,k)-primitive(n,x+y,k) == defect
                    assert primitive(n,x,k)-primitive(n+1,x,k) == (x if n == i else 0)
                    comparisons += 1
    return dict(blocks=8, levels=9, cut_samples=boundaries, row_tests=comparisons)


def transfer():
    """Rational coordinates on a discrete rank-two block with basis
    (1,0),(2,3), whose integral span has index three. Use one generator
    for an independent second block.
    """
    columns = ((1, 0, 0), (2, 3, 0), (0, 0, 1))

    def coords(x):
        u, v, w = x
        return (Q(3*u-2*v,3), Q(v,3), Q(w))

    for i,x in enumerate(columns):
        assert coords(x) == tuple(int(i == j) for j in range(3))
    data = list(product(range(-2,3), repeat=3))
    weights = [Q(4,7), Q(-9,2), Q(2,9)]

    def lift(x):
        return sum(a*b for a,b in zip(coords(x), weights))

    vals = {x:lift(x) for x in data}
    for x,y in product(data, repeat=2):
        assert lift(tuple(a+b for a,b in zip(x,y))) == vals[x]+vals[y]
    return dict(triples=len(data), additivity_pairs=len(data)**2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    print(json.dumps({"dyadic":finite_groups(), "truncations":truncations(),
                      "rational":transfer()}, sort_keys=True, indent=2))
