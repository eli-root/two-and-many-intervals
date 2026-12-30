"""Section 7: three intervals at order n = 4 (genus 6), numerically.

Five end points are equally spaced on [0, 1] and the sixth is at infinity. A
Moebius map brings them to finite positions, which does not change the curve.
We print Theta_{E8+E8}/Theta_{D16+} - 1 at two cutoffs, and the same number for
four intervals at order n = 3 with seven equally spaced points.
"""
from multiprocessing import Pool
import mpmath as m
from theta_series import periods, ratio


def one(job):
    N, n, L, C = job
    d = 2*N - 2
    ends = [2*m.mpf(i)/(d + i) for i in range(d + 1)] + [2]
    Z, err = periods(n, ends, L)
    assert err < m.mpf(10)**-30
    return m.re(ratio(Z, C)[0])


if __name__ == '__main__':
    jobs = [(3, 4, 36, 28), (3, 4, 42, 34), (4, 3, 36, 28), (4, 3, 42, 34)]
    with Pool() as pool:
        r = pool.map(one, jobs)
    for k, (N, n) in ((0, (3, 4)), (2, (4, 3))):
        print(f"N = {N}, n = {n}: {m.nstr(r[k], 12)} and "
              f"{m.nstr(r[k+1], 12)} at the higher cutoff")
        assert abs(r[k] - r[k+1]) < 1e-9
    assert abs(r[1] - m.mpf('4.75796905e-4')) < 1e-11
    assert abs(r[3] - m.mpf('3.03126920e-4')) < 1e-11
