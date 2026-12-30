import ManyRegion.A
import ManyRegion.Separation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Basic

namespace ManyRegion.Invariant
open MeasureTheory Finset
open scoped Classical Matrix
noncomputable section

abbrev K (S : Signature) := (x : S.X) → unitary (Matrix (Fin (S.dim x)) (Fin (S.dim x)) ℝ)
variable {S : Signature}

local instance meas (S : Signature) : MeasurableSpace (K S) := borel _
local instance borelK (S : Signature) : BorelSpace (K S) := ⟨rfl⟩

def volumeK (S : Signature) : Measure (K S) := Measure.haar
local instance (S : Signature) : (volumeK S).IsOpenPosMeasure := by
  unfold volumeK
  infer_instance
local instance (S : Signature) : IsFiniteMeasure (volumeK S) := by
  unfold volumeK
  infer_instance

def mat (g : K S) : Rotations S := fun x => (g x).val

def poly (S : Signature) : Subalgebra ℝ (Family S → ℝ) :=
  Algebra.adjoin ℝ {f | ∃ a i, f = fun T => T a i}

def diagrams (S : Signature) : Set (Family S → ℝ) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Diagram S V E),
    f = fun T => contract T G}

/-- Orthogonal FFT in Reynolds form. The Haar average of a coordinate
polynomial is in the real span of closed tensor diagrams. -/
def OrthogonalFFT (S : Signature) : Prop :=
  ∀ p ∈ poly S, (fun T => ∫ g : K S, p (rotate (mat g) T) ∂(volumeK S)) ∈
    Submodule.span ℝ (diagrams S)

private theorem averaged (fft : OrthogonalFFT S) {T U : Family S} (h : ClosedEq T U)
    (p : Family S → ℝ) (hp : p ∈ poly S) :
    (∫ g : K S, p (rotate (mat g) T) ∂(volumeK S)) =
      ∫ g : K S, p (rotate (mat g) U) ∂(volumeK S) := by
  suffices ∀ f ∈ Submodule.span ℝ (diagrams S), f T = f U from this _ (fft p hp)
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨V,E,fv,fe,G,rfl⟩ := hf
    exact h V E G
  | zero => rfl
  | add x y _ _ hx hy => simp [hx,hy]
  | smul a x _ hx => simp [hx]

def sq (U T : Family S) : ℝ := ∑ a, ∑ i : Index S a, (T a i - U a i)^2

private theorem sq_poly (U : Family S) : sq U ∈ poly S := by
  have h : sq U = ∑ a, ∑ i : Index S a, ((fun T : Family S => T a i) -
      algebraMap ℝ (Family S → ℝ) (U a i))^2 := by
    ext T
    simp [sq,Finset.sum_apply]
  rw [h]
  apply Subalgebra.sum_mem
  intro a _
  apply Subalgebra.sum_mem
  intro i _
  exact (poly S).pow_mem ((poly S).sub_mem (Algebra.subset_adjoin ⟨a,i,rfl⟩)
    ((poly S).algebraMap_mem _)) _

private theorem test_poly (U : Family S) (p : Polynomial ℝ) :
    (fun T => p.eval (sq U T)) ∈ poly S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact (poly S).add_mem hp hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact (poly S).mul_mem ((poly S).algebraMap_mem a) ((poly S).pow_mem (sq_poly U) n)

private theorem action_one (U : Family S) : rotate (mat (1 : K S)) U = U := by
  funext a i
  unfold rotate
  rw [Fintype.sum_eq_single i]
  · simp [mat]
  · intro j hj
    obtain ⟨x,hx⟩ : ∃ x, i x ≠ j x := by
      by_contra! he; exact hj (funext he).symm
    rw [prod_eq_zero (mem_univ x) (by simp [mat,hx]),mul_zero]

private theorem sq_cont (U T : Family S) :
    Continuous (fun g : K S => sq U (rotate (mat g) T)) := by
  unfold sq rotate mat
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro i _
  refine Continuous.pow (Continuous.sub ?_ continuous_const) _
  apply continuous_finsetSum
  intro j _
  refine continuous_const.mul (continuous_finsetProd _ fun x _ => ?_)
  exact ((continuous_apply (x : S.X)).subtypeVal).matrix_elem _ _

private theorem eq_of_sq {U T : Family S} (h : sq U T = 0) : T = U := by
  funext a i
  unfold sq at h
  have ha := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).mp h a (mem_univ _)
  have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ha i (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- Use only the Haar averages of polynomials of squared distance to the second family. -/
theorem match_of_closed (fft : OrthogonalFFT S) {T U : Family S} (h : ClosedEq T U) :
    ∃ g : Rotations S, Orthogonal g ∧ rotate g T = U := by
  have mom (p : Polynomial ℝ) := averaged fft h (fun X => p.eval (sq U X)) (test_poly U p)
  have hh := zero_from_moments (K := K S) (volumeK S)
    (fun g => sq U (rotate (mat g) T)) (fun g => sq U (rotate (mat g) U))
    (sq_cont U T) (sq_cont U U)
    (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) 1
    (by rw [action_one]; simp [sq])
  obtain ⟨g,hg⟩ := hh mom
  refine ⟨mat g, fun x => ?_, eq_of_sq hg⟩
  simpa [mat,Matrix.star_eq_conjTranspose] using (g x).property.1

/-- B with exactly the Reynolds form of the orthogonal FFT as input. -/
theorem tensor_lemma (fft : ∀ S, OrthogonalFFT S) : B := by
  intro S T U h
  exact match_of_closed (fft S) (rigid_determines S T U h)

#print axioms match_of_closed
#print axioms tensor_lemma

/-- A concrete boundary case of FFT. With no tensor coordinates every
function of the tensor family is a multiple of the empty contraction. -/
theorem fft_empty (S : Signature) [IsEmpty S.Label] : OrthogonalFFT S := by
  let G : Diagram S Empty Empty := {
    tag := Empty.elim
    col := Empty.elim
    a := Empty.elim
    b := Empty.elim
    port := fun v => v.elim
    ne := fun e => e.elim
    colour := fun v => v.elim
    ends := fun v => v.elim }
  have h : (fun T => contract T G) ∈ Submodule.span ℝ (diagrams S) :=
    Submodule.subset_span ⟨Empty, Empty, inferInstance, inferInstance, G, rfl⟩
  have all (f : Family S → ℝ) : f ∈ Submodule.span ℝ (diagrams S) := by
    have eq : f = f 0 • (fun T => contract T G) := by
      funext T
      have ht : T = 0 := Subsingleton.elim _ _
      simp [ht,contract]
    rw [eq]
    exact Submodule.smul_mem _ _ h
  exact fun p _ => all _

#print axioms fft_empty

end
end ManyRegion.Invariant
