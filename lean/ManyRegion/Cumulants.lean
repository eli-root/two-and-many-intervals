import ManyRegion.MGF

namespace ManyRegion.Charges
open Filter Topology
noncomputable section

variable {d : ℕ} {q : ℝ} (L K : Submodule ℤ (Space d)) [DiscreteTopology L] [DiscreteTopology K]

lemma log_germ (hq : 0 < q) (hu : q < 1) (x y : Space d)
    (he : ∀ k, 3 ≤ k → cumulant q L x k = cumulant q K y k) :
    ∃ c : ℝ, (fun t => logR L q x t - logR K q y t) =ᶠ[𝓝 0] (fun t => t^2 * c) := by
  let f := logR L q x - logR K q y
  have a := log_analytic L hq hu x
  have b := log_analytic K hq hu y
  let c := iteratedDeriv 2 f 0 / 2
  refine ⟨c, analytic_ext (f := f) (a.sub b) ((analyticAt_id.pow 2).mul analyticAt_const) ?_⟩
  intro n
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  by_cases h : n = 2
  · subst n; norm_num [c,Nat.factorial]; ring
  simp only [h,↓reduceIte,Nat.cast_zero,zero_mul]
  unfold f
  rw [iteratedDeriv_sub a.contDiffAt b.contDiffAt, sub_eq_zero]
  rcases (show n = 0 ∨ n = 1 ∨ 3 ≤ n by omega) with rfl|rfl|hn
  · simp [logR,real_zero L hq hu,real_zero K hq hu]
  · simp [log_deriv]
  · exact he n hn

lemma continuation (hq : 0 < q) (hu : q < 1) (x y : Space d)
    (he : ∀ k, 3 ≤ k → cumulant q L x k = cumulant q K y k) :
    ∃ c : ℝ, ∀ t : ℝ, phi q L (t • x) =
      (Real.exp (t*t*c) : ℂ) * phi q K (t • y) := by
  obtain ⟨c,hc⟩ := log_germ L K hq hu x y he
  have pos (J : Submodule ℤ (Space d)) [DiscreteTopology J] (z : Space d) :
      ∀ᶠ t in 𝓝 0, 0 < R J q z t := by
    have a : AnalyticAt ℝ (R J q z) 0 := by
      simpa only [real_M,Complex.ofReal_re] using
        ((entire J hq hu z).analyticAt ((0:ℝ) : ℂ)).re_ofReal
    exact a.continuousAt.eventually (lt_mem_nhds (by rw [real_zero J hq hu]; norm_num))
  have real_eq : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), M L q x t =
      Complex.exp ((t:ℂ)^2 * c) * M K q y t := by
    filter_upwards [hc,pos L x,pos K y] with t h h1 h2
    change Real.log (R L q x t) - Real.log (R K q y t) = t^2 * c at h
    have hh := congrArg Real.exp (sub_eq_iff_eq_add.mp h)
    rw [Real.exp_log h1,Real.exp_add,Real.exp_log h2] at hh
    rw [real_M,real_M,hh,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_pow]
  have tc : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have diff : Differentiable ℂ (fun z : ℂ => Complex.exp (z^2*c) * M K q y z) :=
    (by fun_prop : Differentiable ℂ (fun z : ℂ => Complex.exp (z^2*c))).mul (entire K hq hu y)
  have eq : M L q x = fun z => Complex.exp (z^2*c) * M K q y z :=
    AnalyticOnNhd.eq_of_frequently_eq (fun z _ => (entire L hq hu x).analyticAt z)
      (fun z _ => diff.analyticAt z) (tc.frequently ((real_eq.filter_mono nhdsWithin_le_nhds).frequently))
  refine ⟨-c,fun t => ?_⟩
  rw [← imag_M,← imag_M,eq,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_neg]
  dsimp only
  rw [mul_pow,Complex.I_sq]
  ring_nf

variable [IsZLattice ℝ L] [IsZLattice ℝ K]

theorem from_cumulants (hq : 0 < q) (hu : q < 1) (G : Space d ≃ₗᵢ[ℝ] Space d)
    (he : ∀ x k, 3 ≤ k → cumulant q L x k = cumulant q K (G x) k) :
    ∃ Q, tilt q L K G Q := by
  refine ⟨0,fun x => ?_⟩
  obtain ⟨c,h⟩ := continuation L K hq hu x (G x) (he x)
  have eq (t : ℝ) : ‖phi q L (t • x)‖ = Real.exp (t*t*c) * ‖phi q K (t • G x)‖ := by
    rw [h,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : 0 ≤ c := no_decay L hq hu x (by
    intro t
    rw [eq]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (bound K hq hu _))
  have h2 : 0 ≤ -c := no_decay K hq hu (G x) (by
    intro t
    have hh := bound L hq hu (t • x)
    rw [eq] at hh
    rw [mul_neg,Real.exp_neg]
    simpa using (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hh)
  have hc : c = 0 := by linarith
  simpa [hc] using h 1

theorem lattice_result : ManyRegion.D := by
  intro d L K _ _ _ _ q hq hu G
  exact ⟨lattice_endgame L K hq hu G, from_cumulants L K hq hu G⟩

#print axioms continuation
#print axioms from_cumulants
#print axioms lattice_result
end
end ManyRegion.Charges
