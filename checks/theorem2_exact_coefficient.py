"""Theorem 2: the table of Casimir eigenvalues and the exact coefficient.

The tensor square of the adjoint representation is decomposed with Weyl's
character formula, in exact arithmetic. This gives the eigenvalues kappa of K,
the numbers Tr(G^2 (K+1)), and the coefficient 124436480/4782969.
Needs sympy.
"""
from collections import Counter
from fractions import Fraction as F
from sympy import eye


def spectrum(t):
    """{kappa: dimension} on the tensor square of the adjoint, and h."""
    r = int(t[1:])
    C = 2*eye(r)
    for i in range(1, r):
        j = i-1 if i < r-1 or t[0] == 'A' else {'D': r-3, 'E': 2}[t[0]]
        C[i, j] = C[j, i] = -1
    a = [tuple(map(int, row)) for row in C.tolist()]
    inv = [tuple(F(int(x.p), int(x.q)) for x in row)
           for row in C.inv().tolist()]
    labels = lambda v: tuple(sum(x*y for x, y in zip(row, v)) for row in a)

    # positive roots, by reflections that increase the height
    roots = [tuple(int(j == i) for j in range(r)) for i in range(r)]
    seen = set(roots)
    for v in roots:
        for j, x in enumerate(labels(v)):
            if x < 0:
                u = v[:j] + (v[j]-x,) + v[j+1:]
                if u not in seen:
                    roots.append(u)
                    seen.add(u)
    theta = max(roots, key=sum)
    adj, h, d = labels(theta), sum(theta) + 1, 2*len(roots) + r

    # highest weights in the tensor square, by antisymmetrization
    mult = Counter()
    weights = roots + [tuple(-x for x in v) for v in roots] + [(0,)*r]*r
    for mu in weights:
        p = tuple(1 + x + y for x, y in zip(adj, labels(mu)))
        sign = 1
        while min(p) < 0:
            j = p.index(min(p))
            p = tuple(x - p[j]*y for x, y in zip(p, a[j]))
            sign = -sign
        if min(p) > 0:
            mult[p] += sign

    spec = Counter()
    for p, m in mult.items():
        if not m:
            continue
        assert m > 0
        dim = F(1)
        for v in roots:
            dim *= F(sum(x*y for x, y in zip(p, v)), sum(v))
        casimir = sum((p[i]-1)*inv[i][j]*(p[j]+1)
                      for i in range(r) for j in range(r))
        kappa = casimir/2 - 2*h
        assert kappa.denominator == dim.denominator == 1
        spec[int(kappa)] += m*int(dim)
    assert sum(spec.values()) == d*d
    return spec, h


value = {}
for t in ('E8', 'D16'):
    spec, h = spectrum(t)
    assert h == 30
    value[t] = sum(dim*(k*k + h*k)**2*(k + 1) for k, dim in spec.items())
    print(t, ", ".join(f"{dim} ({k})" for k, dim in sorted(spec.items())))
    print(f"   Tr(G^2 (K+1)) = {value[t]}")

delta = 2*value['E8'] - value['D16']
coefficient = F(-3*delta, 9*81**4)
print("difference:", delta)
print("coefficient in Theorem 2:", coefficient, "=", float(coefficient))
assert value == {'E8': -1848096000, 'D16': -336407040}
assert coefficient == F(124436480, 4782969)
