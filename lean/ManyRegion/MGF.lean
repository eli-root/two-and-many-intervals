import ManyRegion.D
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.IteratedFDeriv

namespace ManyRegion.Charges
open Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {d : ℕ} {q : ℝ} (L : Submodule ℤ (Space d)) [DiscreteTopology L]

def M (q : ℝ) (x : Space d) (z : ℂ) : ℂ :=
  (∑' l : L, (weight q l.val : ℂ) * Complex.exp (z * ⟪x,l.val⟫_ℝ)) / (mass q L : ℂ)

def R (q : ℝ) (x : Space d) (t : ℝ) : ℝ :=
  (∑' l : L, weight q l.val * Real.exp (t * ⟪x,l.val⟫_ℝ)) / mass q L

def logR (q : ℝ) (x : Space d) : ℝ → ℝ := fun t => Real.log (R L q x t)

omit [DiscreteTopology L] in
theorem real_M (q : ℝ) (x : Space d) (t : ℝ) : M L q x t = (R L q x t : ℂ) := by
  simp only [M,R, Complex.ofReal_div, Complex.ofReal_tsum, Complex.ofReal_mul,Complex.ofReal_exp]

omit [DiscreteTopology L] in
theorem imag_M (q : ℝ) (x : Space d) (t : ℝ) :
    M L q x (Complex.I*t) = phi q L (t • x) := by
  simp only [M,phi,mass,real_inner_smul_left,Complex.ofReal_mul,mul_assoc]

/-- A wider Gaussian dominates each complex exponential tilt on a bounded disk. -/
theorem entire (hq : 0 < q) (hu : q < 1) (x : Space d) :
    Differentiable ℂ (M L q x) := by
  let b := -(Real.log q)/4
  have hb : 0 < b := by have := Real.log_neg hq hu; unfold b; linarith
  let Q := Real.exp (-2*b)
  have hQ : 0 < Q := Real.exp_pos _
  have hQ' : Q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  intro z
  let A := ‖z‖ + 1
  let C := (A*‖x‖)^2 / (4*b)
  let f (l : L) (w : ℂ) := (weight q l.val : ℂ) * Complex.exp (w * ⟪x,l.val⟫_ℝ)
  have bound (l : L) (w : ℂ) (hw : w ∈ Metric.ball 0 A) :
      ‖f l w‖ ≤ Real.exp C * weight Q l.val := by
    have hwa : ‖w‖ ≤ A := (show ‖w‖ < A by simpa using hw).le
    let t := ‖l.val‖
    have hu' : (w * (⟪x,l.val⟫_ℝ : ℂ)).re ≤ A*‖x‖*t := by
      refine le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) ?_
      rw [norm_mul,Complex.norm_real,mul_assoc]
      exact mul_le_mul hwa (norm_inner_le_norm _ _) (norm_nonneg _) ((norm_nonneg w).trans hwa)
    have hsq : A*‖x‖*t ≤ C + b*t^2 := by
      have hc : C*(4*b) = (A*‖x‖)^2 := div_mul_cancel₀ _ (by positivity)
      apply le_of_mul_le_mul_right _ (show 0 < 4*b by positivity)
      nlinarith only [hc, sq_nonneg (A*‖x‖ - 2*b*t)]
    unfold f
    rw [norm_mul, Complex.norm_real,Real.norm_of_nonneg (weight_pos hq _).le,Complex.norm_exp,
        weight,weight,Real.rpow_def_of_pos hq,Real.rpow_def_of_pos hQ,real_inner_self_eq_norm_sq,
        ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    have he : Real.log Q = -2*b := Real.log_exp _
    have hq' : Real.log q = -4*b := by unfold b; ring
    rw [he,hq']
    change -4*b*(t^2/2) + _ ≤ C + -2*b*(t^2/2)
    linarith
  have diff : DifferentiableOn ℂ (fun w => ∑' l, f l w) (Metric.ball 0 A) :=
    Complex.differentiableOn_tsum_of_summable_norm (F := f)
      ((gaussian L hQ hQ').mul_left (Real.exp C))
      (fun l => by unfold f; fun_prop) Metric.isOpen_ball bound
  exact (diff.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [A]))).div_const _

lemma real_zero (hq : 0 < q) (hu : q < 1) (x : Space d) : R L q x 0 = 1 := by
  simpa [R,mass] using div_self (mass_pos L hq hu).ne'

lemma log_analytic (hq : 0 < q) (hu : q < 1) (x : Space d) : AnalyticAt ℝ (logR L q x) 0 := by
  have ha : AnalyticAt ℝ (R L q x) 0 := by
    simpa only [real_M,Complex.ofReal_re] using
      ((entire L hq hu x).analyticAt ((0:ℝ) : ℂ)).re_ofReal
  exact ha.log (by rw [real_zero L hq hu]; norm_num)

omit [DiscreteTopology L] in
lemma log_deriv (q : ℝ) (x : Space d) : deriv (logR L q x) 0 = 0 := by
  have he : (fun t => logR L q x (-t)) = logR L q x := by
    funext t
    unfold logR R
    congr 2
    rw [← Equiv.tsum_eq (Equiv.neg L) (fun l : L => weight q l.val *
      Real.exp ((-t) * ⟪x,l.val⟫_ℝ))]
    simp [weight,inner_neg_right]
  have h := deriv_comp_neg (logR L q x) 0
  rw [he,neg_zero] at h
  linarith

theorem analytic_ext {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : ∀ n, iteratedDeriv n f 0 = iteratedDeriv n g 0) :
    f =ᶠ[𝓝 0] g := by
  obtain ⟨p,r,hp⟩ := hf
  obtain ⟨q,s,hq⟩ := hg
  have he (n : ℕ) : p.coeff n = q.coeff n := by
    have hn : n.factorial • p.coeff n = n.factorial • q.coeff n :=
      (hp.factorial_smul 1 n).trans ((h n).trans (hq.factorial_smul 1 n).symm)
    simp only [nsmul_eq_mul] at hn
    exact mul_left_cancel₀ (by positivity : (n.factorial:ℝ) ≠ 0) hn
  filter_upwards [hasFPowerSeriesAt_iff'.mp ⟨r,hp⟩, hasFPowerSeriesAt_iff'.mp ⟨s,hq⟩]
    with t ht hu
  simp_rw [he] at ht
  exact ht.unique hu

end
end ManyRegion.Charges
