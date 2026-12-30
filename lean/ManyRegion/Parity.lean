import ManyRegion.B
import Mathlib.MeasureTheory.Group.Integral

namespace ManyRegion.Invariant
open MeasureTheory Finset
open scoped Classical
noncomputable section
variable {S : Signature}

local instance mK (S : Signature) : MeasurableSpace (K S) := borel _
local instance bK (S : Signature) : BorelSpace (K S) := ⟨rfl⟩
local instance lK (S : Signature) : (volumeK S).IsMulLeftInvariant := by
  unfold volumeK; infer_instance

def reflect (x : S.X) : K S := fun y =>
  if x = y then ⟨-1, by simp [unitary]⟩ else 1

lemma reflect_action (x : S.X) (g : K S) (T : Family S) (a : S.Label) (i : Index S a) :
    rotate (mat (reflect x * g)) T a i =
      (if x ∈ S.slots a then (-1 : ℝ) else 1) * rotate (mat g) T a i := by
  have sign : (∏ y : ↥(S.slots a), if x = y.val then (-1 : ℝ) else 1) =
      if x ∈ S.slots a then (-1 : ℝ) else 1 := by
    by_cases hx : x ∈ S.slots a
    · rw [Fintype.prod_eq_single (⟨x,hx⟩ : ↥(S.slots a)) (fun y hy =>
        ite_eq_right (fun h => hy (Subtype.ext h.symm)))]
      simp [hx]
    · rw [prod_eq_one (fun y _ => ite_eq_right (fun h : x = y.val => hx (h.symm ▸ y.property)))]
      simp [hx]
  unfold rotate
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have eq (y : ↥(S.slots a)) :
      mat (reflect x * g) y (i y) (j y) =
        (if x = y.val then (-1 : ℝ) else 1) * mat g y (i y) (j y) := by
    change ((reflect x y).val * (g y).val) (i y) (j y) = _
    by_cases h : x = y.val <;> simp [reflect,h,mat]
  simp_rw [eq, prod_mul_distrib, sign]
  ring

/-- Every monomial with an odd number of slots of any one colour
has zero Reynolds average, in every dimension. -/
theorem odd_average {V : Type} [Fintype V] (a : V → S.Label)
    (i : ∀ v, Index S (a v)) (x : S.X)
    (h : Odd #{v | x ∈ S.slots (a v)}) (T : Family S) :
    (∫ g : K S, ∏ v, rotate (mat g) T (a v) (i v) ∂(volumeK S)) = 0 := by
  apply integral_eq_zero_of_mul_left_eq_neg (g := reflect x)
  intro g
  simp_rw [reflect_action]
  rw [prod_mul_distrib, ← prod_filter, prod_const, h.neg_one_pow,neg_one_mul]

#print axioms odd_average
end
end ManyRegion.Invariant
