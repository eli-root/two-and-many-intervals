/-
Checks of the definitions used in the project. This file imports the project and changes nothing in it.
Run from this folder after `lake build`:  lake env lean Check.lean
Part 1 (Check1): `Rigid` equals Mathlib's connectivity, `contract` equals the textbook sum.
Part 2 (Check2): the assumption in target B is equivalent to the textbook first fundamental theorem.
Part 3 (Check3): the two halves of target D joined into one statement, and two sanity checks.
Part 4: the headline theorems have exactly the types in Statement.lean, with their axioms.
-/
import ManyRegion
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

section
open ManyRegion Finset
namespace Check1
variable {S : Signature} {V E : Type}

/-- The simple graph under a diagram: parallel edges merged. -/
def shadow (G : Diagram S V E) : SimpleGraph V where
  Adj u v := ∃ e, (G.a e = u ∧ G.b e = v) ∨ (G.a e = v ∧ G.b e = u)
  symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, h.symm⟩⟩
  loopless := ⟨fun u ⟨e, h⟩ => G.ne e (by rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact h.trans h'.symm)⟩

/-- `Rigid` is Mathlib's connectivity after deleting any one or two vertices. -/
theorem rigid_iff [Fintype V] (G : Diagram S V E) :
    Rigid G ↔ 4 ≤ Fintype.card V ∧
      ∀ p q : V, ((shadow G).induce {v | v ≠ p ∧ v ≠ q}).Preconnected := by
  unfold Rigid
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun q => ⟨?_, ?_⟩
  · rintro h ⟨u, hu⟩ ⟨v, hv⟩
    let P : V → Prop := fun x => ∃ hx : x ∈ {v | v ≠ p ∧ v ≠ q},
      ((shadow G).induce {v | v ≠ p ∧ v ≠ q}).Reachable ⟨u, hu⟩ ⟨x, hx⟩
    have key := h P (by
      intro e h1 h2 h3 h4
      constructor
      · rintro ⟨hx, r⟩
        exact ⟨⟨h3, h4⟩, r.trans (SimpleGraph.Adj.reachable (by
          exact ⟨e, .inl ⟨rfl, rfl⟩⟩))⟩
      · rintro ⟨hx, r⟩
        exact ⟨⟨h1, h2⟩, r.trans (SimpleGraph.Adj.reachable (by
          exact ⟨e, .inr ⟨rfl, rfl⟩⟩))⟩) u v hu.1 hu.2 hv.1 hv.2
    exact (key.mp ⟨hu, SimpleGraph.Reachable.refl _⟩).2
  · intro h P hP v w h1 h2 h3 h4
    obtain ⟨walk⟩ := h ⟨v, h1, h2⟩ ⟨w, h3, h4⟩
    have : ∀ (x y : {v | v ≠ p ∧ v ≠ q}),
        ((shadow G).induce {v | v ≠ p ∧ v ≠ q}).Walk x y → (P x.1 ↔ P y.1) := by
      intro x y k
      induction k with
      | nil => rfl
      | @cons x y z hxy _ ih =>
        refine Iff.trans ?_ ih
        obtain ⟨e, ⟨h5, h6⟩ | ⟨h5, h6⟩⟩ := hxy
        · have := hP e (h5 ▸ x.2.1) (h5 ▸ x.2.2) (h6 ▸ y.2.1) (h6 ▸ y.2.2)
          rwa [h5, h6] at this
        · have := hP e (h5 ▸ y.2.1) (h5 ▸ y.2.2) (h6 ▸ x.2.1) (h6 ▸ x.2.2)
          rw [h5, h6] at this
          exact this.symm
    exact this _ _ walk

/-- One label with three slots of colours 0, 1, 2, of any dimensions. -/
abbrev Three (d : Fin 3 → ℕ) : Signature where
  X := Fin 3
  Label := Unit
  dim := d
  slots := fun _ => univ
  arity := by simp

def col6 : Fin 6 → Fin 3 | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2
def port4 : Fin 4 → Fin 3 → Fin 6
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 4
  | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 5
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 5
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 4

/-- The tetrahedron, with its three pairs of opposite edges in the three colours. -/
def tetra (d : Fin 3 → ℕ) : Diagram (Three d) (Fin 4) (Fin 6) where
  tag _ := ()
  col := col6
  a := ![0, 2, 0, 1, 0, 1]
  b := ![1, 3, 2, 3, 3, 2]
  ne := by decide
  port v x := port4 v x.1
  colour := by
    have h : ∀ (v : Fin 4) (x : Fin 3), col6 (port4 v x) = x := by decide
    exact fun v x => h v x.1
  ends := by
    intro v e
    have h : (∃ x : Fin 3, port4 v x = e) ↔
      v = (![0, 2, 0, 1, 0, 1] : Fin 6 → Fin 4) e ∨ v = (![1, 3, 2, 3, 3, 2] : Fin 6 → Fin 4) e := by
      revert v e; decide
    rw [← h]
    exact ⟨fun ⟨x, hx⟩ => ⟨x.1, hx⟩, fun ⟨x, hx⟩ => ⟨⟨x, mem_univ _⟩, hx⟩⟩

def tA : Fin 6 → Fin 4 := ![0, 2, 0, 1, 0, 1]
def tB : Fin 6 → Fin 4 := ![1, 3, 2, 3, 3, 2]
lemma joined : ∀ v w : Fin 4, v ≠ w → ∃ e, (tA e = v ∧ tB e = w) ∨ (tA e = w ∧ tB e = v) := by
  decide

theorem tetra_rigid (d : Fin 3 → ℕ) : Rigid (tetra d) := by
  refine ⟨by simp, fun p q P h v w h1 h2 h3 h4 => ?_⟩
  by_cases hvw : v = w
  · rw [hvw]
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := joined v w hvw
  · exact h e h1 h2 h3 h4
  · exact (h e h3 h4 h1 h2).symm

variable {d : Fin 3 → ℕ}
/-- An ordinary three-index array as a tensor family. -/
def tens (t : Fin (d 0) → Fin (d 1) → Fin (d 2) → ℝ) : Family (Three d) :=
  fun _ i => t (i ⟨0, mem_univ _⟩) (i ⟨1, mem_univ _⟩) (i ⟨2, mem_univ _⟩)

def st6 : State (tetra d) ≃
    (Fin (d 0) × Fin (d 0)) × (Fin (d 1) × Fin (d 1)) × (Fin (d 2) × Fin (d 2)) where
  toFun s := ((s 0, s 1), (s 2, s 3), (s 4, s 5))
  invFun p := fun e => match e with
    | 0 => p.1.1 | 1 => p.1.2 | 2 => p.2.1.1 | 3 => p.2.1.2 | 4 => p.2.2.1 | 5 => p.2.2.2
  left_inv s := by funext e; fin_cases e <;> rfl
  right_inv p := rfl

/-- `contract` on the tetrahedron is the textbook sum, for every array and all dimensions. -/
theorem tetra_value (t : Fin (d 0) → Fin (d 1) → Fin (d 2) → ℝ) :
    contract (tens t) (tetra d) =
      ∑ i : Fin (d 0) × Fin (d 0), ∑ j : Fin (d 1) × Fin (d 1), ∑ k : Fin (d 2) × Fin (d 2),
        t i.1 j.1 k.1 * t i.1 j.2 k.2 * t i.2 j.1 k.2 * t i.2 j.2 k.1 := by
  simp_rw [← Fintype.sum_prod_type']
  let _ : DecidableEq (Fin 6) := fun _ _ => Classical.propDecidable _
  unfold contract
  apply Fintype.sum_equiv st6
  intro s
  rw [Fin.prod_univ_four]
  rfl

/-- Two copies of the tensor joined along all slots. -/
def theta (d : Fin 3 → ℕ) : Diagram (Three d) (Fin 2) (Fin 3) where
  tag _ := ()
  col := id
  a _ := 0
  b _ := 1
  ne := by decide
  port _ x := x.1
  colour _ _ := rfl
  ends v e := by
    refine ⟨fun _ => ?_, fun _ => ⟨⟨e, mem_univ _⟩, rfl⟩⟩
    revert v; decide

theorem theta_not_rigid : ¬ Rigid (theta d) := fun h => by have := h.1; simp at this

def st3 : State (theta d) ≃ Fin (d 0) × Fin (d 1) × Fin (d 2) where
  toFun s := (s 0, s 1, s 2)
  invFun p := fun e => match e with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
  left_inv s := by funext e; fin_cases e <;> rfl
  right_inv p := rfl

theorem theta_value (t : Fin (d 0) → Fin (d 1) → Fin (d 2) → ℝ) :
    contract (tens t) (theta d) = ∑ i, ∑ j, ∑ k, t i j k ^ 2 := by
  simp_rw [← Fintype.sum_prod_type']
  let _ : DecidableEq (Fin 3) := fun _ _ => Classical.propDecidable _
  unfold contract
  apply Fintype.sum_equiv st3
  intro s
  rw [Fin.prod_univ_two, sq]
  rfl

/-- What target A buys on the smallest example: rigid networks alone fix the norm,
although the norm itself is not a rigid network. -/
theorem norm_from_rigid (t u : Fin (d 0) → Fin (d 1) → Fin (d 2) → ℝ)
    (h : RigidEq (tens t) (tens u)) : ∑ i, ∑ j, ∑ k, t i j k ^ 2 = ∑ i, ∑ j, ∑ k, u i j k ^ 2 := by
  rw [← theta_value, ← theta_value]
  exact rigid_determines _ _ _ h _ _ _

/-- A number, computed separately in Python. -/
def sample : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j k => 4 * i.val + 2 * j.val + k.val - 3

theorem tetra_number : contract (tens (d := fun _ => 2) sample) (tetra fun _ => 2) = 1264 := by
  rw [tetra_value]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, sample]
  norm_num

/-- `RigidEq` is a real condition: it separates the all-ones array from zero. -/
theorem rigidEq_nontrivial : ¬ RigidEq (tens (d := fun _ => 2) fun _ _ _ => 1)
    (tens (d := fun _ => 2) fun _ _ _ => 0) := by
  intro h
  have := h _ _ _ (tetra_rigid _)
  rw [tetra_value, tetra_value] at this
  norm_num at this

/-- A four-vertex graph that two deletions disconnect: a square with two doubled sides. -/
def port4' : Fin 4 → Fin 3 → Fin 6
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 4
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 5
  | 2, 0 => 1 | 2, 1 => 3 | 2, 2 => 5
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 4
def square (d : Fin 3 → ℕ) : Diagram (Three d) (Fin 4) (Fin 6) where
  tag _ := ()
  col := col6
  a := ![0, 2, 0, 2, 0, 1]
  b := ![1, 3, 1, 3, 3, 2]
  ne := by decide
  port v x := port4' v x.1
  colour := by
    have h : ∀ (v : Fin 4) (x : Fin 3), col6 (port4' v x) = x := by decide
    exact fun v x => h v x.1
  ends := by
    intro v e
    have h : (∃ x : Fin 3, port4' v x = e) ↔
      v = (![0, 2, 0, 2, 0, 1] : Fin 6 → Fin 4) e ∨ v = (![1, 3, 1, 3, 3, 2] : Fin 6 → Fin 4) e := by
      revert v e; decide
    rw [← h]
    exact ⟨fun ⟨x, hx⟩ => ⟨x.1, hx⟩, fun ⟨x, hx⟩ => ⟨⟨x, mem_univ _⟩, hx⟩⟩

def sA : Fin 6 → Fin 4 := ![0, 2, 0, 2, 0, 1]
def sB : Fin 6 → Fin 4 := ![1, 3, 1, 3, 3, 2]
lemma cut13 : ∀ e, sA e ≠ 0 → sA e ≠ 2 → sB e ≠ 0 → sB e ≠ 2 → (sA e = 1 ↔ sB e = 1) := by decide

theorem square_not_rigid : ¬ Rigid (square d) := by
  intro h
  have := h.2 (0 : Fin 4) (2 : Fin 4) (· = (1 : Fin 4)) cut13 (1 : Fin 4) (3 : Fin 4)
    (by decide) (by decide) (by decide) (by decide)
  exact absurd (this.mp rfl) (by decide)

end Check1
end

section
open ManyRegion Finset MeasureTheory
open scoped Matrix
namespace Check2
open Invariant
variable {S : Signature}

/-- The textbook first fundamental theorem for this signature: a polynomial in the tensor
entries that no orthogonal change of coordinates alters is a combination of closed diagrams. -/
def Textbook (S : Signature) : Prop :=
  ∀ p ∈ poly S, (∀ g : Rotations S, Orthogonal g → ∀ T, p (rotate g T) = p T) →
    p ∈ Submodule.span ℝ (diagrams S)

local instance iM (S : Signature) : MeasurableSpace (K S) := borel _
local instance iB (S : Signature) : BorelSpace (K S) := ⟨rfl⟩
local instance iH (S : Signature) : (volumeK S).IsHaarMeasure := by unfold volumeK; infer_instance

lemma mat_orth (g : K S) : Orthogonal (mat g) := fun x => by
  simpa [mat, Matrix.star_eq_conjTranspose] using (g x).property.1

lemma orth_mat (g : Rotations S) (h : Orthogonal g) : ∃ k : K S, mat k = g := by
  refine ⟨fun x => ⟨g x, ?_⟩, rfl⟩
  have h1 := h x
  have h2 := mul_eq_one_comm.mp h1
  constructor <;> simpa [Matrix.star_eq_conjTranspose]

open Classical in
lemma rotate_mul (g h : Rotations S) (T : Family S) :
    rotate (fun x => g x * h x) T = rotate g (rotate h T) := by
  funext a i
  unfold rotate
  simp_rw [Matrix.mul_apply, prod_univ_sum, mul_sum, sum_mul, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [prod_mul_distrib]; ring

/-- A polynomial of the rotated family has continuous coefficients in the rotation. -/
lemma spread {p : Family S → ℝ} (hp : p ∈ poly S) :
    ∃ (I : Type) (_ : Fintype I) (c : I → K S → ℝ) (m : I → Family S → ℝ),
      (∀ i, Continuous (c i)) ∧ (∀ i, m i ∈ poly S) ∧
      ∀ g T, p (rotate (mat g) T) = ∑ i, c i g * m i T := by
  classical
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨a, i, rfl⟩ := hp
    refine ⟨Index S a, inferInstance, fun j g => ∏ x : ↥(S.slots a), mat g x (i x) (j x), fun j T => T a j,
      fun j => ?_, fun j => Algebra.subset_adjoin ⟨a, j, rfl⟩, fun g T => ?_⟩
    · refine continuous_finsetProd _ fun x _ => ?_
      exact ((continuous_apply (x : S.X)).subtypeVal).matrix_elem _ _
    · unfold rotate
      refine Finset.sum_congr ?_ fun j _ => mul_comm _ _
      ext; simp
  | algebraMap r =>
    exact ⟨Unit, inferInstance, fun _ _ => r, fun _ _ => 1, fun _ => continuous_const,
      fun _ => (poly S).one_mem, fun g T => by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨I, _, c, m, h1, h2, h3⟩ := hp
    obtain ⟨J, _, d, n, k1, k2, k3⟩ := hq
    refine ⟨I ⊕ J, inferInstance, Sum.elim c d, Sum.elim m n, ?_, ?_, fun g T => ?_⟩
    · rintro (i | i); exacts [h1 i, k1 i]
    · rintro (i | i); exacts [h2 i, k2 i]
    · simp [h3, k3]
  | mul p q _ _ hp hq =>
    obtain ⟨I, _, c, m, h1, h2, h3⟩ := hp
    obtain ⟨J, _, d, n, k1, k2, k3⟩ := hq
    refine ⟨I × J, inferInstance, fun i g => c i.1 g * d i.2 g, fun i T => m i.1 T * n i.2 T,
      fun i => (h1 _).mul (k1 _), fun i => (poly S).mul_mem (h2 _) (k2 _), fun g T => ?_⟩
    simp only [Pi.mul_apply, h3, k3, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma cont_int {c : K S → ℝ} (h : Continuous c) : Integrable c (volumeK S) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The compact group's left Haar measure is also right invariant. -/
lemma right_inv (h : K S) (c : K S → ℝ) (hc : Continuous c) :
    ∫ g, c (g * h) ∂(volumeK S) = ∫ g, c g ∂(volumeK S) := by
  have hm : Measurable (fun g : K S => g * h) := (continuous_mul_const h).measurable
  let ν := (volumeK S).map (fun g => g * h)
  have : ν.IsMulLeftInvariant := isMulLeftInvariant_map_mul_right _
  have : IsFiniteMeasure ν := inferInstance
  have e := Measure.isMulInvariant_eq_smul_of_compactSpace ν (volumeK S)
  have tot : ν Set.univ = (volumeK S) Set.univ := by
    simp only [ν]; rw [Measure.map_apply hm MeasurableSet.univ]; simp
  have one : Measure.haarScalarFactor ν (volumeK S) = 1 := by
    rw [e] at tot
    simp only [smul_apply] at tot
    have pos : (volumeK S) Set.univ ≠ 0 := (isOpen_univ.measure_pos _ ⟨1, trivial⟩).ne'
    have fin : (volumeK S) Set.univ ≠ ⊤ := measure_ne_top _ _
    have := (ENNReal.mul_eq_right pos fin).mp (by simpa [ENNReal.smul_def] using tot)
    exact_mod_cast this
  rw [one, one_smul] at e
  calc ∫ g, c (g * h) ∂(volumeK S) = ∫ g, c g ∂ν :=
        (integral_map hm.aemeasurable hc.aestronglyMeasurable).symm
    _ = _ := by rw [e]

/-- The hypothesis of target B is the textbook theorem, no more and no less. -/
theorem fft_iff_textbook (S : Signature) : OrthogonalFFT S ↔ Textbook S := by
  constructor
  · intro h p hp inv
    have hh := h p hp
    have e : (fun T => ∫ g : K S, p (rotate (mat g) T) ∂(volumeK S)) =
        ((volumeK S).real Set.univ) • p := by
      funext T
      simp [inv _ (mat_orth _)]
    have ne : (volumeK S).real Set.univ ≠ 0 := by
      have pos : (volumeK S) Set.univ ≠ 0 := (isOpen_univ.measure_pos _ ⟨1, trivial⟩).ne'
      simpa [Measure.real, ENNReal.toReal_eq_zero_iff] using pos
    rw [e] at hh
    simpa [smul_smul, inv_mul_cancel₀ ne] using
      Submodule.smul_mem _ ((volumeK S).real Set.univ)⁻¹ hh
  · intro h p hp
    obtain ⟨I, _, c, m, h1, h2, h3⟩ := spread hp
    apply h
    · have e : (fun T => ∫ g : K S, p (rotate (mat g) T) ∂(volumeK S)) =
          ∑ i, (∫ g, c i g ∂(volumeK S)) • m i := by
        funext T
        simp_rw [h3]
        rw [integral_finsetSum _ fun i _ => (cont_int (h1 i)).mul_const _]
        simp [integral_mul_const]
      rw [e]
      exact (poly S).sum_mem fun i _ => (poly S).smul_mem (h2 i) _
    · intro g hg T
      obtain ⟨k, rfl⟩ := orth_mat g hg
      have : ∀ g : K S, p (rotate (mat g) (rotate (mat k) T)) = p (rotate (mat (g * k)) T) := by
        intro g; rw [← rotate_mul]; rfl
      simp_rw [this]
      refine right_inv k (fun g => p (rotate (mat g) T)) ?_
      simp_rw [h3]
      exact continuous_finsetSum _ fun i _ => (h1 i).mul continuous_const

/-- So target B rests on the textbook theorem alone. -/
theorem tensor_lemma_from_textbook (h : ∀ S, Textbook S) : ManyRegion.B :=
  tensor_lemma fun S => (fft_iff_textbook S).mpr (h S)
end Check2
end

section
open ManyRegion Finset
namespace Check3
/-- D, both halves joined: equal cumulants of order at least 3 match the lattices. -/
theorem lattices_from_cumulants (d : ℕ) (L K : Submodule ℤ (Charges.Space d))
    [DiscreteTopology L] [DiscreteTopology K] [IsZLattice ℝ L] [IsZLattice ℝ K]
    (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (G : Charges.Space d ≃ₗᵢ[ℝ] Charges.Space d)
    (h : ∀ x k, 3 ≤ k → Charges.cumulant q L x k = Charges.cumulant q K (G x) k) :
    G '' (L : Set (Charges.Space d)) = (K : Set (Charges.Space d)) := by
  obtain ⟨a, b⟩ := Charges.lattice_result d L K q h0 h1 G
  obtain ⟨Q, hQ⟩ := b h
  exact (a Q hQ).2

/-- The Gaussian weight and its transform at zero. -/
theorem phi_zero (d : ℕ) (L : Submodule ℤ (Charges.Space d)) [DiscreteTopology L]
    [IsZLattice ℝ L] (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : Charges.phi q L 0 = 1 :=
  (Charges.periods L h0 h1 0).mpr fun l => ⟨0, by simp⟩

/-- The tilt premise can be met: a lattice against itself. -/
theorem tilt_self (d : ℕ) (L : Submodule ℤ (Charges.Space d)) (q : ℝ) :
    Charges.tilt q L L (LinearIsometryEquiv.refl ℝ _) 0 := fun x => by simp

end Check3
end

section Headlines
example : ManyRegion.A := ManyRegion.rigid_determines
example : (∀ S, ManyRegion.Invariant.OrthogonalFFT S) → ManyRegion.B := ManyRegion.Invariant.tensor_lemma
example : ManyRegion.D := ManyRegion.Charges.lattice_result
end Headlines
#check @ManyRegion.rigid_determines
#print axioms ManyRegion.rigid_determines
#check @ManyRegion.Invariant.tensor_lemma
#print axioms ManyRegion.Invariant.tensor_lemma
#check @ManyRegion.Charges.lattice_result
#print axioms ManyRegion.Charges.lattice_result
#check @ManyRegion.Network.network_sum
#print axioms ManyRegion.Network.network_sum
#check @ManyRegion.Network.count
#print axioms ManyRegion.Network.count
#check @ManyRegion.Network.rigid_graph
#print axioms ManyRegion.Network.rigid_graph
#check @ManyRegion.Network.partition_recovery
#print axioms ManyRegion.Network.partition_recovery
#check @ManyRegion.Sheets.subdirect
#print axioms ManyRegion.Sheets.subdirect
#check @ManyRegion.Sheets.character
#print axioms ManyRegion.Sheets.character
#print axioms Check1.rigid_iff
#print axioms Check1.tetra_rigid
#print axioms Check1.tetra_value
#print axioms Check1.tetra_number
#print axioms Check1.theta_value
#print axioms Check1.theta_not_rigid
#print axioms Check1.square_not_rigid
#print axioms Check1.norm_from_rigid
#print axioms Check1.rigidEq_nontrivial
#print axioms Check2.fft_iff_textbook
#print axioms Check2.tensor_lemma_from_textbook
#print axioms Check3.lattices_from_cumulants
#print axioms Check3.phi_zero
#print axioms Check3.tilt_self
