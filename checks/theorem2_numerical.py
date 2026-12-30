"""Theorem 2 without Lie algebras: the coefficient from theta series.

Four intervals of length t at the points 0, 1, 2, 3 and order n = 3. The part of
Theta_{E8+E8}/Theta_{D16+} - 1 that is odd in the first three lengths is
divided by t^12 and by prod (z_i - z_j)^{-2} = 1/144. The error is even in t,
so three steps of Richardson extrapolation remove t^2, t^4 and t^6.
"""
from itertools import product
from multiprocessing import Pool
from fractions import Fraction
import mpmath as m
from theta_series import periods, ratio

RUNS = [('0.08', 60, 52), ('0.04', 80, 58), ('0.02', 95, 66),
        ('0.01', 125, 80)]                 # length t, quadrature nodes, cutoff


def one(job):
    i, signs = job
    t, L, C = m.mpf(RUNS[i][0]), RUNS[i][1], RUNS[i][2]
    # a negative length exchanges the two ends of an interval
    ends = [p + s*t*k/2 for p, s in enumerate(signs + (1,)) for k in (-1, 1)]
    Z, err = periods(3, ends, L)
    assert err < m.mpf(10)**-15
    r, _ = ratio(Z, C)
    return i, signs[0]*signs[1]*signs[2]*m.re(r)


if __name__ == '__main__':
    jobs = [(i, s) for i in range(len(RUNS))[::-1]
            for s in product((1, -1), repeat=3)]
    total = [m.mpf(0)]*len(RUNS)
    with Pool() as pool:
        for i, x in pool.imap_unordered(one, jobs):
            total[i] += x
    v = [144*total[i]/(8*m.mpf(RUNS[i][0])**12) for i in range(len(RUNS))]
    for (t, _, _), x in zip(RUNS, v):
        print(f"t = {t}: {m.nstr(x, 12)}")
    for k in (4, 16, 64):
        v = [(k*b - a)/(k - 1) for a, b in zip(v, v[1:])]
    exact = m.mpf(124436480)/4782969
    print("extrapolated:", m.nstr(v[0], 12))
    print("exact:       ", m.nstr(exact, 12))
    assert abs(v[0] - exact) < 1e-8
