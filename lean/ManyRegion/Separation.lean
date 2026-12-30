import Statement
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace ManyRegion
open MeasureTheory Set
open scoped Classical

/-- Polynomial tests detect a zero of a continuous nonnegative function on a
compact parameter space with a full-support measure. -/
theorem zero_from_moments {K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (f g : K → ℝ) (hf : Continuous f) (hg : Continuous g) (hn : ∀ x, 0 ≤ f x)
    (x : K) (hx : g x = 0)
    (mom : ∀ p : Polynomial ℝ, (∫ y, p.eval (f y) ∂μ) = ∫ y, p.eval (g y) ∂μ) :
    ∃ y, f y = 0 := by
  by_contra! no
  have ne : (univ : Set K).Nonempty := ⟨x,mem_univ x⟩
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn ne hf.continuousOn
  have pos : 0 < f z := lt_of_le_of_ne (hn z) (no z).symm
  let b : ℝ → ℝ := fun t => max (f z - t) 0
  have cb : Continuous b := by unfold b; fun_prop
  have bf (y : K) : b (f y) = 0 :=
    max_eq_right (sub_nonpos.mpr (hz (mem_univ y)))
  have int {a : K → ℝ} (h : Continuous a) : Integrable a μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bg := integral_pos_of_integrable_nonneg_ne_zero (cb.comp hg) (int (cb.comp hg))
    (fun _ => le_max_right _ _) (x := x) (by simp [Function.comp, b, hx, pos.ne', pos.le])
  let I := ∫ y, b (g y) ∂μ
  change 0 < I at bg
  let m := μ.real univ
  have hm : 0 ≤ m := measureReal_nonneg
  let ε := I / (2*m+1)
  have hp : 0 < ε := by unfold ε; positivity
  have hε : ε * (2*m+1) = I := div_mul_cancel₀ _ (by positivity)
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn ne (hf.min hg).continuousOn
  obtain ⟨d,_,hd⟩ := isCompact_univ.exists_isMaxOn ne (hf.max hg).continuousOn
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn _ _ b
    (cb.continuousOn (s := Icc (min (f a) (g a)) (max (f d) (g d)))) ε hp
  have h1 : (∫ y, p.eval (f y) ∂μ) ≤ ∫ _ : K, ε ∂μ := by
    apply integral_mono (int (p.continuous.comp hf)) (integrable_const _)
    intro y
    have hy := hp' (f y) ⟨le_trans (ha (mem_univ y)) (min_le_left _ _),
      le_trans (le_max_left _ _) (hd (mem_univ y))⟩
    simpa [bf] using (lt_of_le_of_lt (le_abs_self _) hy).le
  have h2 : (∫ y, b (g y) ∂μ) ≤ ∫ y, p.eval (g y) + ε ∂μ := by
    apply integral_mono (int (cb.comp hg)) (int ((p.continuous.comp hg).add continuous_const))
    intro y
    have hy := hp' (g y) ⟨le_trans (ha (mem_univ y)) (min_le_right _ _),
      le_trans (le_max_right _ _) (hd (mem_univ y))⟩
    change b (g y) ≤ p.eval (g y) + ε
    linarith [(abs_lt.mp hy).1]
  rw [integral_add (int (a := fun y => p.eval (g y)) (p.continuous.comp hg)) (integrable_const _),
    integral_const, smul_eq_mul] at h2
  rw [mom p, integral_const, smul_eq_mul] at h1
  change I ≤ _ + m * ε at h2
  change _ ≤ m * ε at h1
  linarith

end ManyRegion
