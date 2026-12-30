# Lean files

These files verify two steps of the paper in Lean 4: the key graph step of the tensor lemma, and the final step that recovers the lattice.

| Step in the paper | Theorem in Lean | Status |
|---|---|---|
| Lemma 10: contractions along rigid graphs determine all closed contractions | `ManyRegion.rigid_determines` in `A.lean` | proved |
| Lemma 10: the isometries | `ManyRegion.Invariant.tensor_lemma` in `B.lean` | proved from the first fundamental theorem for the orthogonal group, which is a hypothesis |
| Theorem 3, end of Step 4: equal cumulants of order three and higher give isometric lattices | `ManyRegion.Charges.lattice_result` in `D.lean` and `Cumulants.lean` | proved |
| Proposition 9: the graph expansion, the counting of sheets, and recovering a rigid graph from its cycles | `ManyRegion.Network` in `G.lean` and `Whitney.lean` | these parts proved |
| Proposition 8: the character and the unit of the algebra | `ManyRegion.Sheets` in `C.lean` | these parts proved |

The remaining steps of Theorems 3 and 4 are proved in the paper only.

## How to rebuild

Install [Lean](https://lean-lang.org/install/). The right version, Lean 4.37.1, is set in `lean-toolchain`, and Mathlib v4.37.1 is pinned in `lake-manifest.json`. Then run these commands in this folder:

```sh
lake exe cache get
lake build
lake env lean ManyRegion.lean
lake env lean Check.lean
```

The build prints many harmless warnings, which `lake build --log-level=error` hides, and the folder grows to about 8 GB. The third command prints the axioms behind each theorem. They should be only Lean's standard ones: `propext`, `Classical.choice` and `Quot.sound`.

## Where to start

- `Statement.lean` has the definitions and the statements A to D.
- `Check.lean` tests the definitions. For example, it proves that `Rigid` is the same as Mathlib's connectivity after any one or two vertices are deleted.
- `check.py` (Python 3 with numpy) is a small numerical test, separate from the Lean proofs.

AI systems wrote the Lean code under the author's direction.
