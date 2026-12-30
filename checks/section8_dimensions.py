"""Section 8: dim V_1 takes 30 values on Schellekens' list.

The Lie algebras are typed from Table 2 of van Ekeren, Lam, Moeller and
Shimakura (arXiv:2005.12248), without the levels. "^" is a multiplicity.
The two remaining cases have dim V_1 = 0 and dim V_1 = 24 (abelian).
"""
import re

rows = """
D24 D16E8 E8^3 A24 D12^2 A17E7 D10E7^2 A15D9 D8^3 A12^2
A11D7E6 E6^4 A9^2D6 D6^4 A8^3 A7^2D5^2 A6^4 A5^4D4 D4^6 A4^6 A3^8 A2^12 A1^24
E8B8 C10B6 C8F4^2 E7B5F4 D9A7 D8B4^2 C6^2B4 E6C5A5
A9A4B3 D6C4B3^2 C4^4 A7C3^2A3 D5^2A3^2 A5^2B2A2^2 D4^2B2^4 A3^4A1^4 A1^16
E7A5 D7A3G2 E6G2^3 A8A2^2 A5D4A1^3 A2^6
B12 B6^2 B4^3 B3^4 B2^6 A1^12 A8F4 C4A4^2 D4A2^4
C7A3 E6B2A2 A7A1^3 D5C3A1^2 A3^3A1
D6A1^2 A4^2 C5G2A1 A5B2A1 A6 D5A1 F4A2 D4A2 C4
""".split()


def dim(t, r):
    if t == 'A':
        return r*(r + 2)
    if t in 'BC':
        return r*(2*r + 1)
    if t == 'D':
        return r*(2*r - 1)
    return {('E', 6): 78, ('E', 7): 133, ('E', 8): 248,
            ('F', 4): 52, ('G', 2): 14}[t, r]


dims = [sum(dim(t, int(r))*int(k or 1)
            for t, r, k in re.findall(r'([A-G])(\d+)(?:\^(\d+))?', row))
        for row in rows] + [0, 24]
values = sorted(set(dims))
print(f"{len(dims)} theories, {len(values)} values of dim V_1:")
print(*values)
assert len(set(rows)) == 69 and len(dims) == 71 and len(values) == 30
