"""Theorem 2: the contraction identities used in the proof.

For su(3) and su(4), with structure constants normalized to long roots of
norm 2, we check
  T(A,A,A) = 0,  T(A,A,B) = -T(A,B,B) = -Tr(G^2 K),  T(P,B,B) = Tr(G^2),
and that the contraction for one insertion Psi' is -Tr(G K^2).
"""
import itertools
import numpy as np


def su(n):
    """Orthonormal basis of su(n) for the trace form."""
    g = []
    for i, j in itertools.combinations(range(n), 2):
        m = np.zeros((n, n), complex); m[i, j] = m[j, i] = 1; g.append(m)
        m = np.zeros((n, n), complex); m[i, j] = -1j; m[j, i] = 1j; g.append(m)
    for k in range(1, n):
        m = np.zeros((n, n), complex)
        m[range(k), range(k)] = 1; m[k, k] = -k; g.append(m)
    g = np.array(g)
    norm = np.sqrt(np.einsum('aij,aji->a', g, g).real)
    return g/norm[:, None, None]


for n in (3, 4):
    T, h = su(n), n                         # h = dual Coxeter number, level 1
    d = len(T)
    com = np.einsum('aij,bjk->abik', T, T)
    com = com - com.transpose(1, 0, 2, 3)
    f = np.einsum('abij,cji->abc', com, T)  # f-hat of the paper
    assert np.allclose(np.einsum('acd,bcd->ab', f, f), -2*h*np.eye(d))

    K = np.einsum('xzi,yti->xyzt', f, f).reshape(d*d, d*d)
    G = K @ K + h*K
    trG2 = np.trace(G @ G).real
    trG2K = np.trace(G @ G @ K).real
    trGK2 = np.trace(G @ K @ K).real

    A = np.einsum('abe,cde->abcd', f, f)
    B = np.einsum('ace,dbe->abcd', f, f)
    P = np.einsum('ab,cd->abcd', np.eye(d), np.eye(d)).astype(complex)

    def contract(R, S, U):
        """Three four-index tensors joined by four factors f."""
        X = np.einsum('abcd,ast,buv->cdstuv', R, f, f, optimize=True)
        X = np.einsum('cdstuv,sumn->cdtvmn', X, S, optimize=True)
        X = np.einsum('cdtvmn,cmp->dtvnp', X, f, optimize=True)
        X = np.einsum('dtvnp,dnq->tvpq', X, f, optimize=True)
        return np.einsum('tvpq,tvpq->', X, U).real

    # one insertion Psi' at the fourth point: eight factors f
    m = np.einsum('abx,aci->bxci', f, f)
    m = np.einsum('bxci,cdy->bxidy', m, f, optimize=True)
    m = np.einsum('bxidy,xyz->bidz', m, f, optimize=True)
    k = np.einsum('efz,egi->fzgi', f, f)
    k = np.einsum('fzgi,dfj->zgidj', k, f, optimize=True)
    k = np.einsum('zgidj,gbj->zidb', k, f, optimize=True)
    one_prime = np.einsum('bidz,zidb->', m, k).real

    rows = [("T(A,A,A)", contract(A, A, A), 0),
            ("T(A,A,B)", contract(A, A, B), -trG2K),
            ("T(A,B,B)", contract(A, B, B), trG2K),
            ("T(P,B,B)", contract(P, B, B), trG2),
            ("one Psi'", one_prime, -trGK2)]
    for name, value, expected in rows:
        print(f"su({n}): {name} = {value:.6f}, expected {expected:.6f}")
        assert abs(value - expected) < 1e-6*max(1, abs(expected))
