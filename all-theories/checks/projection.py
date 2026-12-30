"""Lemma 15: oscillator states with e_0 = 0 whose function b(d) is constant for d outside H_m.
The proof shows that such a state other than the vacuum has weight at least n/(2m).  We list all states up to that
weight and find the smallest weight that occurs."""
import math
def search(n, m, top):
    off = [d for d in range(n) if d % (n // m)]
    C = [[2 * math.cos(2 * math.pi * l * d / n) for d in off] for l in range(n)]
    def rec(l, left, b):
        if left == 0:
            return max(b) - min(b) < 1e-9
        if l == n:
            return False
        for e in range(left + 1):
            if rec(l + 1, left - e, [x + e * y for x, y in zip(b, C[l])] if e else b):
                return True
        return False
    for E in range(1, top + 1):
        if rec(1, E, [0.0] * len(off)):
            return E
    return None
ok = True
for n, m in [(8, 2), (8, 4), (16, 2), (16, 4), (16, 8), (32, 4), (32, 8), (32, 16)]:
    E = search(n, m, n // (2 * m)); ok &= E == n // (2 * m)
    print(f"n={n} m={m}: smallest weight {E}, bound {n//(2*m)}")
print("PASS" if ok else "FAIL")
