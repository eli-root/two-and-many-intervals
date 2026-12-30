import Statement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Logic.Equiv.Fin.Rotate

namespace ManyRegion.Lift
open Finset Matrix
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem entries (M : Matrix ι ι ℝ) (i j : ι) (n : ℕ) :
    (M^(n+1)) i j = ∑ f : Fin n → ι,
      ∏ k : Fin (n+1), M (@Fin.cons n (fun _ => ι) i f k) (@Fin.snoc n (fun _ => ι) f j k) := by
  induction n generalizing i with
  | zero => simp [Fin.snoc]
  | succ n ih =>
    rw [pow_succ' M, Matrix.mul_apply, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)),
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    rw [ih, mul_sum]
    apply sum_congr rfl
    intro f _
    conv_rhs => rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv, ← Fin.cons_snoc_eq_snoc_cons]

theorem trace_cycle (M : Matrix ι ι ℝ) (n : ℕ) :
    trace (M^(n+1)) = ∑ f : Fin (n+1) → ι, ∏ i, M (f i) (f (i+1)) := by
  rw [trace, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [diag_apply, entries]
  apply sum_congr rfl
  intro f _
  apply prod_congr rfl
  intro i _
  change M (@Fin.cons n (fun _ => ι) x f i) (@Fin.snoc n (fun _ => ι) f x i) = M (@Fin.cons n (fun _ => ι) x f i) (@Fin.cons n (fun _ => ι) x f (i+1))
  rw [← finRotate_apply]
  cases i using Fin.lastCases with
  | last => simp
  | cast j =>
    have h : finRotate (n+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [h, Fin.cons_succ, Fin.snoc_castSucc]

/-- The descending spans of the tails of a sequence of powers stabilize.
In particular x^k is a combination of powers starting at k+4. -/
private lemma tail {R : Type} [Ring R] [Algebra ℝ R] [FiniteDimensional ℝ R] (x : R) :
    ∃ k : ℕ, x^k ∈ Submodule.span ℝ {y : R | ∃ m : ℕ, k+4 ≤ m ∧ y = x^m} := by
  let s (n : ℕ) := Submodule.span ℝ {y : R | ∃ m : ℕ, n ≤ m ∧ y = x^m}
  let d (n : ℕ) := Module.finrank ℝ (s n)
  have h : ∃ j : ℕ, ∃ n : ℕ, d n = j := ⟨_,0,rfl⟩
  obtain ⟨k,hk⟩ := Nat.find_spec h
  have le : s (k+4) ≤ s k := Submodule.span_mono (by
    rintro y ⟨m,hm,rfl⟩
    exact ⟨m,by omega,rfl⟩)
  have b : d k ≤ d (k+4) := hk ▸ Nat.find_min' h ⟨k+4,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le le b
  refine ⟨k, show x^k ∈ s (k+4) from ?_⟩
  rw [eq]
  exact Submodule.subset_span ⟨k,le_rfl,rfl⟩

private lemma remainder {R : Type} [Ring R] [Algebra ℝ R] [FiniteDimensional ℝ R]
    (x : R) (L : R →ₗ[ℝ] ℝ) (h : ∀ m : ℕ, 4 ≤ m → L (x^m) = 0) :
    ∃ y : R, L y = 0 ∧ IsNilpotent (x-y) := by
  obtain ⟨k,hk⟩ := tail x
  have repr (u : R) (hu : u ∈ Submodule.span ℝ {y : R | ∃ m : ℕ, k+4 ≤ m ∧ y = x^m}) :
      ∃ w : R, Commute x w ∧ u = x^k * w ∧ L (x*w) = 0 := by
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨m,hm,rfl⟩ := hz
      refine ⟨x^(m-k), (Commute.refl x).pow_right _, ?_, ?_⟩
      · rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ m)]
      · rw [← pow_succ']
        exact h _ (by omega)
    | zero => exact ⟨0, Commute.zero_right _, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨w,hw,rfl,h1⟩ := hu
      obtain ⟨z,hz,rfl,h2⟩ := hv
      exact ⟨w+z,hw.add_right hz, by simp [mul_add,h1,h2]⟩
    | smul c u _ hu =>
      obtain ⟨w,hw,rfl,h1⟩ := hu
      exact ⟨c • w,hw.smul_right c, by simp [h1]⟩
  obtain ⟨w,hw,he,hl⟩ := repr _ hk
  refine ⟨x*w,hl,k+1,?_⟩
  have hh : x^k * (1-w) = 0 := by rw [mul_sub,mul_one,sub_eq_zero]; exact he
  rw [show x-x*w = x*(1-w) by rw [mul_sub,mul_one],
    ((Commute.one_right x).sub_right hw).mul_pow, pow_succ' x, pow_succ' (1-w),
    ← mul_assoc, mul_assoc x (x^k), hh, mul_zero, zero_mul]

theorem recover (M N : Matrix ι ι ℝ) (h : ∀ m : ℕ, 4 ≤ m → (M^m).trace = (N^m).trace) :
    M.trace = N.trace := by
  let L : Matrix ι ι ℝ × Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p => p.1.trace - p.2.trace
      map_add' := by intros; simp; abel
      map_smul' := by intros; simp [mul_sub] }
  obtain ⟨⟨a,b⟩,hz,k,hk⟩ := remainder (M,N) L (by
    intro m hm
    change ((M,N)^m).1.trace - ((M,N)^m).2.trace = 0
    simp [h m hm])
  have ma : (M-a)^k = 0 := by simpa using congrArg Prod.fst hk
  have nb : (N-b)^k = 0 := by simpa using congrArg Prod.snd hk
  have u := (Matrix.isNilpotent_trace_of_isNilpotent ⟨k,ma⟩).eq_zero
  have v := (Matrix.isNilpotent_trace_of_isNilpotent ⟨k,nb⟩).eq_zero
  rw [trace_sub, sub_eq_zero] at u v
  exact u.trans ((sub_eq_zero.mp (show a.trace - b.trace = 0 from hz)).trans v.symm)

end
end ManyRegion.Lift
