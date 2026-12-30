import Statement
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

namespace ManyRegion.Charges
open Filter Topology Module
open scoped InnerProductSpace
noncomputable section

variable {d : ℕ} {q : ℝ} (L : Submodule ℤ (Space d)) [DiscreteTopology L]

lemma weight_pos (hq : 0 < q) (x : Space d) : 0 < weight q x :=
  Real.rpow_pos_of_pos hq _

lemma gaussian (hq : 0 < q) (hu : q < 1) :
    Summable (fun l : L => weight q l.val) := by
  let b := -(Real.log q)/2
  have hb : 0 < b := by have := Real.log_neg hq hu; unfold b; linarith
  let r : ℝ := -↑(finrank ℤ L) - 1
  have he : (fun t : ℝ => Real.exp (-b*t^2)) =o[atTop] (fun t => t^r) :=
    (exp_neg_mul_sq_isLittleO_exp_neg hb).trans (by
      simpa using isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ)<1) r)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (he.bound (by norm_num : (0:ℝ)<1))
  apply Summable.of_norm_bounded_eventually (ZLattice.summable_norm_rpow L r (by unfold r; linarith))
  have H : IsClosed (X := Space d) L := L.toAddSubgroup.isClosed_of_discreteTopology
  refine ((Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    (Metric.isBounded_closedBall (x := (0 : Space d)) (r := R)) H).preimage_embedding
    (.subtype _)).subset ?_
  intro t ht
  have h : ‖t‖ ≤ R := by
    by_contra! h
    apply ht
    have heq : weight q t.val = Real.exp (-b * ‖t‖ ^ 2) := by
      rw [weight,Real.rpow_def_of_pos hq,real_inner_self_eq_norm_sq]
      change Real.exp (Real.log q * (‖t‖ ^ 2 / 2)) = _
      unfold b
      congr 1
      ring
    change ‖weight q t.val‖ ≤ ‖t‖^r
    rw [heq]
    simpa only [one_mul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg t) r)] using hR ‖t‖ h.le
  exact ⟨by simpa using h, t.property⟩

def mass (q : ℝ) (L : Submodule ℤ (Space d)) := ∑' l : L, weight q l.val

lemma mass_pos (hq : 0 < q) (hu : q < 1) : 0 < mass q L :=
  (gaussian L hq hu).tsum_pos (fun _ => (weight_pos hq _).le) 0 (weight_pos hq _)

def wave (x : Space d) (l : L) := Circle.exp ⟪x,l.val⟫_ℝ

def average (q : ℝ) (z : L → Circle) : ℂ :=
  (∑' l : L, (weight q l.val : ℂ) * (z l : ℂ)) / (mass q L : ℂ)

omit [DiscreteTopology L] in
lemma phi_average (q : ℝ) (x : Space d) : phi q L x = average L q (wave L x) := by
  simp only [phi,average,mass,wave,Circle.coe_exp,mul_comm Complex.I]

lemma avg_cont (hq : 0 < q) (hu : q < 1) : Continuous (average L q) := by
  unfold average
  apply Continuous.div_const
  apply continuous_tsum _ (gaussian L hq hu)
  · intro l z
    simp [ abs_of_pos (weight_pos hq _)]
  · intro l
    exact continuous_const.mul (continuous_apply l).subtypeVal

lemma avg_one (hq : 0 < q) (hu : q < 1) : average L q 1 = 1 := by
  have h : (mass q L : ℂ) ≠ 0 := by exact_mod_cast (mass_pos L hq hu).ne'
  simp [average, ← Complex.ofReal_tsum]
  exact div_self h

lemma avg_bound (hq : 0 < q) (hu : q < 1) (z : L → Circle) : ‖average L q z‖ ≤ 1 := by
  let f (l : L) := (weight q l.val : ℂ) * (z l : ℂ)
  have hf : (fun l => ‖f l‖) = fun l : L => weight q l.val := by
    ext l; simp [f,abs_of_pos (weight_pos hq _)]
  have hs : Summable (fun l => ‖f l‖) := hf.symm ▸ gaussian L hq hu
  have h := norm_tsum_le_tsum_norm hs
  rw [hf] at h
  rw [average,norm_div,Complex.norm_real,Real.norm_of_nonneg (mass_pos L hq hu).le]
  exact (div_le_one (mass_pos L hq hu)).mpr h

/-- Positive real multiples at least one return arbitrarily close to one.
Use adjacent elements of a convergent subsequence in the product of circles. -/
theorem recurrence [IsZLattice ℝ L] (hq : 0 < q) (hu : q < 1) (x : Space d)
    {c : ℝ} (hc : c < 1) : ∃ t : ℝ, 1 ≤ t ∧ c < ‖phi q L (t • x)‖ := by
  let z (j : ℕ) := wave L ((j : ℝ) • x)
  obtain ⟨a,u,hm,ht⟩ := CompactSpace.tendsto_subseq z
  have ht' : Tendsto (fun k => z (u (k+1)) / z (u k)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (ht.comp (tendsto_add_atTop_nat 1)).div' ht
  have tend := ((avg_cont L hq hu).continuousAt.tendsto.comp ht').norm
  rw [avg_one L hq hu,norm_one] at tend
  obtain ⟨k,hk⟩ := (tend.eventually (lt_mem_nhds hc)).exists
  refine ⟨(u (k+1) : ℝ) - u k, ?_, ?_⟩
  · apply le_sub_iff_add_le.mpr
    exact_mod_cast (show 1+u k ≤ u (k+1) by rw [add_comm]; exact hm (Nat.lt_succ_self k))
  · rw [phi_average]
    have heq : wave L (((u (k+1) : ℝ) - u k) • x) = z (u (k+1)) / z (u k) := by
      funext l
      simp [wave,z,sub_smul,inner_sub_left,Circle.exp_sub]
    rw [heq]
    exact hk

end
end ManyRegion.Charges
