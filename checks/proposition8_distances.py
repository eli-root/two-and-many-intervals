"""Proposition 8: the field Y generates the differences of distances.

The product (4) of the paper is run in exact arithmetic modulo a prime, for the
groups h = 0, 2, 6, 30 together with the extra stress tensor factor. For each
even n = 2A from 10 to 20 we generate the algebra of Y and check that
  * its dimension is 4A + 1,
  * no single X_{e_j} lies in it,
  * all A - 1 elements X_{e_j} - 2 X_{e_A} lie in it.
Python standard library only.
"""

H = (0, 2, 6, 30)


def prime_and_root(n):
    """A prime p = 1 mod n and a primitive n-th root of unity mod p."""
    for p in range(1000//n*n + 1, 100000, n):
        if any(p % k == 0 for k in range(2, int(p**.5) + 1)):
            continue
        for a in range(2, p):
            u = pow(a, (p - 1)//n, p)
            if all(pow(u, k, p) != 1 for k in range(1, n)):
                return p, u


def check(n):
    p, u = prime_and_root(n)
    A = n//2
    inv = lambda x: pow(x, -1, p)
    in_all_groups = lambda x: x*len(H) + [0]

    def star(x, y):
        res = []
        for j, h in enumerate(H):
            k = j*(A + 1)
            U, V = x[k:k+A+1], y[k:k+A+1]
            U += U[-2:0:-1]                # even functions on Z/n
            V += V[-2:0:-1]
            for r in range(A + 1):
                t = sum(U[l]*V[r-l] for l in range(n))
                res.append((t + h*(U[0]*V[r] + V[0]*U[r] - U[r]*V[r])) % p)
        return res + [x[-1]*y[-1] % p]

    basis = {}

    def reduce(x, add):
        """Row reduction. Returns True if x lies in the span."""
        for i, c in enumerate(x):
            if not c:
                continue
            if i not in basis:
                if add:
                    basis[i] = [a*inv(c) % p for a in x]
                return False
            x[i:] = [(a - c*b) % p for a, b in zip(x[i:], basis[i][i:])]
        return True

    S = (n*n - 1)*inv(3) % p
    # sin^{-2}(pi j/n) = -4 u^j/(u^j - 1)^2
    s = [0] + [-4*u**j*inv((u**j - 1)**2) % p for j in range(1, A + 1)]
    Y = sum(([-S*inv(1 + h) % p] + s[1:] for h in H), []) + [-S % p]
    reduce(Y, True)
    i = 0
    while i < len(basis):
        b = list(basis.values())
        for v in b[:i+1]:
            reduce(star(b[i], v), True)
        i += 1
    single = sum(reduce(in_all_groups([int(j == d) for j in range(A + 1)]),
                        False) for d in range(1, A + 1))
    diffs = sum(reduce(in_all_groups([(int(j == d) - 2*int(j == A)) % p
                                      for j in range(A + 1)]), False)
                for d in range(1, A))
    print(f"n = {n}: dimension {len(basis)} (expected {4*A + 1}), "
          f"single distances {single} (0), differences {diffs} ({A - 1})")
    assert (len(basis), single, diffs) == (4*A + 1, 0, A - 1)


for n in range(10, 21, 2):
    check(n)
