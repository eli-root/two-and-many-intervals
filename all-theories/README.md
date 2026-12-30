# Many intervals determine every unitary holomorphic conformal field theory

Eli Root, December 30, 2026

We prove that the vacuum Rényi entropies of arbitrarily many intervals determine every unitary holomorphic conformal field theory in two dimensions. It is enough to know them at orders running through infinitely many powers of two. In mathematical terms, a unitary, strongly rational, holomorphic vertex operator algebra is determined, among all such algebras with the same central charge, by its partition functions on the cyclic curves wⁿ = ∏ (z − uᵢ)/(z − vᵢ).

**Paper:** [PDF](Many-Intervals-All-Theories_Paper_2026-12-30.pdf) · [one-page summary](Many-Intervals-All-Theories_One-Pager_2026-12-30.pdf)

This is the second of two papers. [The first](../README.md) proves the same for theories built from even unimodular lattices, and shows that two intervals are not enough to tell E₈×E₈ from Spin(32)/Z₂.

## Results

- **Many intervals determine the theory** (Theorem 1), for every unitary holomorphic theory with a given central charge.
- **All surfaces** (Corollary 2). The Reconstruction Conjecture of Carpi and Codogni holds for two unitary holomorphic theories. The surfaces that come from intervals are enough.
- **Finitely many theories** (Corollary 24). For a finite set of such theories with the same central charge, one large enough order and one number of intervals tell all of them apart. The paper gives no values for these numbers.

**The idea.** A short interval inserts sums of products of fields on different copies of the theory. New fields first appear in pairs, mixed with products of fields already known. We put many copies of a small experiment inside a larger one and join the copies by pairs of known fields. The resulting networks measure the known fields while the unknown ones are still present. This lets us subtract the known part and read off the new fields, one weight at a time. The theory is finitely generated, so finitely many steps are enough.

**What it rests on.** Published theorems on conformal blocks by Gui and by Gui and Zhang, and the current algebra and the tensor lemma of the first paper. Corollary 2 also uses results of Carpi and Codogni. The step to check first is Proposition 18, where rotations found separately at each point are shown to be one isomorphism. The programs here do not test it.

**Earlier work.** If all surfaces are allowed, a recent preprint of Shen ([version 2, 2026](https://hexagonmath.org/2612.07761v2)) announces that the partition functions in all genera determine every simple unitary vertex operator algebra, holomorphic or not. Our theorem uses only the surfaces that come from intervals. The paper has the full references.

## Files

- [The paper](Many-Intervals-All-Theories_Paper_2026-12-30.pdf) (PDF, 20 pages, with [LaTeX source](Many-Intervals-All-Theories_Paper_2026-12-30.tex))
- [One-page summary](Many-Intervals-All-Theories_One-Pager_2026-12-30.pdf) (PDF, with [LaTeX source](Many-Intervals-All-Theories_One-Pager_2026-12-30.tex))
- [checks](checks): nine Python programs that test formulas of the paper in examples. `python run_all.py` runs them all in under a minute

**AI use.** AI systems found, proved and cross-checked these results under the author's direction. No human expert has checked them yet.
