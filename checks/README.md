# Checks for "Two intervals cannot tell E8×E8 from Spin(32)/Z2, and many intervals can"

These programs check the formulas and numbers in the paper. They need Python 3.8 or later.

```
pip install -r requirements.txt
python run_all.py
```

`run_all.py` runs everything in under a minute on four cores and prints PASS or FAIL for each check. Each program also runs on its own, for example `python theorem1_identity.py`.

| Program | What it checks | Method |
|---|---|---|
| `theorem1_identity.py` | Theorem 1: the polynomial identity behind the proof, genus 0 to 5 | exact integers at random points |
| `lemmas6_7_torus.py` | Lemmas 6 and 7 together, on a torus with one short interval at n = 2, for the lattices E8³ and D24⁺ | numerical, 12 digits |
| `proposition8_distances.py` | Proposition 8: which fields Y generates, for n = 10 to 20 | exact arithmetic modulo a prime |
| `theorem2_contractions.py` | Theorem 2: the contraction identities, for su(3) and su(4) | numerical |
| `theorem2_exact_coefficient.py` | Theorem 2: the table of eigenvalues and the coefficient 124436480/4782969 | exact arithmetic, Weyl's character formula |
| `theorem2_numerical.py` | Theorem 2: the same coefficient from theta series, without Lie algebras | numerical, gives 26.0165767332 against the exact 26.0165767330 |
| `section7_three_intervals.py` | Section 7: the value 4.758 × 10⁻⁴ for three intervals at n = 4 | numerical, two cutoffs |
| `section8_dimensions.py` | Section 8: dim V₁ takes 30 values on Schellekens' list | count from the published table |

`theta_series.py` holds the period matrices and theta series that two of the programs use.

Lemma 10, Proposition 9 and the proof of Theorem 3 are proved in the paper and have no program here.

AI systems wrote these programs under the author's direction.
