# Two intervals cannot tell E₈×E₈ from Spin(32)/Z₂, and many intervals can

Eli Root, December 30, 2026

We prove that the vacuum Rényi entropies of two intervals, at every integer order n ≥ 2, are the same for the E₈×E₈ and Spin(32)/Z₂ chiral conformal field theories, and that the entropies of four intervals tell the two apart, at order 3. More generally, the entropies of arbitrarily many intervals, at orders running through infinitely many powers of two, determine every theory built from an even unimodular lattice.

**Paper:** [PDF](Two-And-Many-Intervals_Paper_2026-12-30.pdf) · [one-page summary](Two-And-Many-Intervals_One-Pager_2026-12-30.pdf)

**Second paper:** [Many intervals determine every unitary holomorphic conformal field theory](all-theories/README.md). It extends the result on many intervals from lattice theories to every unitary holomorphic theory.

**Why it matters.** The two theories, named after the gauge groups of the supersymmetric heterotic strings, have the same spectrum. Headrick, Lawrence and Roberts ([2013](https://arxiv.org/abs/1209.2428)) asked how much of a theory can be learned from the entropies of several intervals. For chiral theories built from even unimodular lattices, the answer is everything.

![Panel a: two intervals on a line give equal entropies at every order, and four intervals give different entropies at order three. Panel b: six short intervals, each joining two of four copies of the theory, form a network with four vertices and six lines.](Two-And-Many-Intervals_Picture_2026-12-30.png)

## Results

- **Two intervals see no difference.** The two theories also agree on any number of intervals at order 2.
- **Four intervals at order 3 see a difference.** For intervals with centres zᵢ and lengths tᵢ, the partition functions, normalized to 1 for short intervals, differ in their Taylor series in the lengths. The coefficient of t₁³t₂³t₃³t₄³ in the difference (E₈×E₈ minus Spin(32)/Z₂) is (124436480/4782969) · ∏ (zᵢ − zⱼ)⁻², with the product over pairs i < j.
- **Many intervals determine the lattice,** for every even unimodular lattice, from infinitely many orders that are powers of two. The entropies at all powers of two single out the lattice theory among all unitary holomorphic theories with the same central charge.
- **Many intervals determine the currents,** for every unitary holomorphic theory: the Lie algebra and its levels, from infinitely many even orders. This separates all 71 theories on Schellekens' list at central charge 24.

**The idea.** The order-n entropy uses n copies of the theory, glued along the intervals. A short interval acts as a sum of terms, and the leading ones join two copies by a product of currents, the fields of weight one. With many short intervals we can pick out which two copies each interval joins, and so build networks. Each vertex is a correlator of currents on one copy, and each line is a summed index. We prove (the tensor lemma, Lemma 10) that networks which stay connected when any two vertices are removed fix the correlators up to rotations of the currents among themselves. These give the Lie algebra of currents. To find the lattice, some of the intervals join the copies in pairs into tori. On a torus states of every charge run around the loop, the currents measure these charges, and the charges are the vectors of the lattice.

**Why believe it.** The paper has full proofs. The number 124436480/4782969 comes from an exact computation with Lie algebras, and a separate numerical computation from theta series gives 26.01657673, in agreement. Lean 4 has verified the key graph step of the tensor lemma and the final step that recovers the lattice.

**What it rests on.** The theorems are about partition functions on the replica surfaces, and the replica trick links them to entropies. The proof for many intervals rests on the tensor lemma. It uses arbitrarily many intervals and infinitely many orders.

## Open questions

1. Do the entropies of many intervals determine every holomorphic theory, including those without currents? The [second paper](all-theories/README.md) proves that they do for unitary theories.
2. How many intervals, and which orders, are enough to separate two given lattices?
3. How much of this survives in the von Neumann entropy, the limit n → 1?

## Files

- [The paper](Two-And-Many-Intervals_Paper_2026-12-30.pdf) (PDF, 13 pages, with [LaTeX source](Two-And-Many-Intervals_Paper_2026-12-30.tex))
- [One-page summary](Two-And-Many-Intervals_One-Pager_2026-12-30.pdf) (PDF, with [LaTeX source](Two-And-Many-Intervals_One-Pager_2026-12-30.tex))
- [checks](checks): eight Python programs for the formulas and numbers in the paper. `python run_all.py` runs them all in about a minute
- [lean](lean): the Lean files, with a [guide](lean/README.md) to rebuilding them
- [all-theories](all-theories): the second paper, with its one-page summary and its own check programs

## Earlier work

The result on two intervals follows from a theorem of Poor (1996), and the paper gives a short direct proof. Codogni ([2016](https://arxiv.org/abs/1306.1183)) found more pairs of lattices that agree on all hyperelliptic curves. If all Riemann surfaces are allowed, Codogni and Shepherd-Barron ([2014](https://arxiv.org/abs/1112.6137)) proved that partition functions separate any two even unimodular lattices, Gaberdiel and Volpato ([2009](https://arxiv.org/abs/0903.4107)) showed that they determine the affine symmetry, and Carpi and Codogni ([2026](https://arxiv.org/abs/2605.26972)) proved that they determine lattice theories among all unitary holomorphic theories. A recent preprint of Shen ([2026](https://hexagonmath.org/2612.07761v2)) announces that they determine every simple unitary vertex operator algebra. Shepherd-Barron ([2013](https://arxiv.org/abs/1306.6253)) proved that the difference between E₈×E₈ and Spin(32)/Z₂ is not zero on a family of genus 6 curves that contains those of four intervals at order 3. Our theorems show that the surfaces that come from intervals are enough. The paper has the full references.

**AI use.** AI systems found, proved and cross-checked these results under the author's direction. No human expert has checked them yet.
