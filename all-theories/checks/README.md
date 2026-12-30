# Checks for "Many intervals determine every unitary holomorphic conformal field theory"

These programs test formulas of the paper in examples. They need Python 3.9 or later.

```
pip install -r requirements.txt
python run_all.py
```

Everything runs in well under a minute. The first lines of each program say what it tests.

| Program | Statement |
|---|---|
| `tails_weight_four.py` | Lemmas 14 and 15 |
| `tails_higher_weight.py` | Lemma 14 at higher weight |
| `tails_cross_terms.py` | Lemma 15, r = 2, with currents and a coset stress tensor |
| `networks_expansion.py` | Proposition 17 |
| `tail_lemma.py` | Lemma 19 |
| `currents_and_distances.py` | Lemma 11 |
| `partial_reversal.py` | Remark after Proposition 17 |
| `closure_recursion.py` | Proposition 20 |
| `projection.py` | Lemma 15, the bound on the weight |

Proposition 18, where the isometries at different points become one isomorphism, is proved in the paper and has no program here.

AI systems wrote these programs under the author's direction.
