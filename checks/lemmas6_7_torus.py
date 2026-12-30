"""Lemmas 6 and 7 together, on a torus with one short interval, n = 2.

The curve is y^2 = prod(z - p_j) with one extra short slit of length t at z0.
Left:  the t^2 coefficient of log(Theta_L / Theta_L') for L = E8^3 and
       L' = D24+, from theta constants (Thomae's formula) at small t.
Right: the same number from the thermal one-point function of the field Y
       of Lemma 7 on the torus.
"""
from itertools import combinations
from mpmath import (mp, mpf, mpc, sqrt, sin, exp, log, pi, quad, linspace,
                    diff, im, nstr)

mp.dps = 30
P = [mpf(0), mpf(1), mpf('2.7'), mpf(4)]


def halves(a):
    n = len(a)
    for S in combinations(range(n), n//2):
        if 0 in S:
            T = [i for i in range(n) if i not in S]
            p = mpf(1)
            for half in (S, T):
                for i, j in combinations(half, 2):
                    p *= (a[i] - a[j])**2
            yield p


def ratio(a):
    """Theta_{E8^3} / Theta_{D24+} on y^2 = prod(x - a_i)."""
    g = len(a)//2 - 1
    q = list(halves(a))
    return (sum(q)**3/mpf(2)**(3*g))/(sum(p**3 for p in q)/mpf(2)**g)


def from_theta_series(z0):
    f = lambda t: log(ratio(P + [z0 - t/2, z0 + t/2])) - log(ratio(P))
    h = mpf(10)**-3
    v = [f(h*k)/(h*k)**2 for k in (1, 2, 4)]
    a, b = (4*v[0] - v[1])/3, (4*v[1] - v[2])/3
    return (16*a - b)/15


def from_currents(z0):
    pol = (z0 - P[0])*(z0 - P[1])*(z0 - P[2])*(z0 - P[3])

    def half_period(i):
        a, b = P[i], P[i+1]
        c, d = [x for x in P if x not in (a, b)]
        z = lambda th: (a + b)/2 + (b - a)/2*sin(th)
        return quad(lambda th: 1/sqrt(-(z(th) - c)*(z(th) - d) + 0j),
                    linspace(-pi/2, pi/2, 5))

    w1, w2 = 2*half_period(1), 2*half_period(0)
    if im(w2/w1) < 0:
        w2 = -w2
    q = exp(2j*pi*w2/w1)
    k = 2j*pi/w1
    r = sqrt(z0 - P[1])
    u = quad(lambda s: 2/sqrt((P[1] + s*s - P[0])*(P[1] + s*s - P[2])
                              * (P[1] + s*s - P[3]) + 0j), [0, r/2, r])
    x = exp(k*2*u)
    M = range(1, 40)
    wp = (mpf(1)/12 + x/(1 - x)**2
          + sum(q**m*(x/(1 - q**m*x)**2 + (1/x)/(1 - q**m/x)**2) for m in M)
          - 2*sum(m*q**m/(1 - q**m) for m in M))
    E4 = lambda q: 1 + 240*sum(m**3*q**m/(1 - q**m) for m in M)
    Delta = lambda q: q*exp(24*sum(log(1 - q**m) for m in M))
    # theta series of a rank 24 lattice whose theory has dim V_1 = N
    theta = lambda q, N: E4(q)**3 + (N - 744)*Delta(q)
    D = lambda N: q*diff(lambda Q: log(theta(Q, N)/Delta(Q)), q,
                         h=mpf(10)**-12)
    val = {}
    for N in (744, 1128):                  # E8^3 and D24+
        h = mpf(N - 24)/24
        val[N] = -k*k/pol*(N*wp + 2*(2 + h)*D(N))
    return -(val[744] - val[1128])/16


for z0 in (mpf('1.4'), mpf('2.2')):
    a, b = from_theta_series(z0), from_currents(z0)
    print(f"z0 = {nstr(z0, 3)}: theta series {nstr(a, 12)}, "
          f"currents {nstr(b.real, 12)}")
    assert abs(a - b) < mpf(10)**-10
