"""Theorem 1: the polynomial identity (sum_S P_S)^2 = 2^g sum_S P_S^2.

S runs over the splittings of 2g+2 points into two halves, and P_S is the
product of all squared differences inside each half. Exact integers, random
points, genus 0 to 5.
"""
from itertools import combinations
import random

random.seed(5)
for g in range(6):
    n = 2*g + 2
    a = random.sample(range(-60, 60), n)
    s1 = s2 = count = 0
    for S in combinations(range(n), g + 1):
        if 0 not in S:
            continue                      # count each splitting once
        T = [i for i in range(n) if i not in S]
        p = 1
        for half in (S, T):
            for i, j in combinations(half, 2):
                p *= (a[i] - a[j])**2
        s1 += p
        s2 += p*p
        count += 1
    ok = s1*s1 == 2**g * s2
    print(f"genus {g}: {count} splittings, identity holds: {ok}")
    assert ok
