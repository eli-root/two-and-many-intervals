import ManyRegion.Gaussian

namespace ManyRegion.Charges
open Module
open scoped InnerProductSpace
noncomputable section

variable {d : ℕ} {q : ℝ} (L K : Submodule ℤ (Space d)) [DiscreteTopology L] [DiscreteTopology K]

lemma bound (hq : 0 < q) (hu : q < 1) (x : Space d) : ‖phi q L x‖ ≤ 1 := by
  rw [phi_average]
  exact avg_bound L hq hu _

def tests (x y : Space d) := ∃ z : ℤ, (z:ℝ) * (2*Real.pi) = ⟪x,y⟫_ℝ

/-- Equality at 1 forces saturation separately at every positive-mass atom. -/
theorem periods (hq : 0 < q) (hu : q < 1) (x : Space d) :
    phi q L x = 1 ↔ ∀ l : L, tests x l.val := by
  let w (l : L) := weight q l.val
  let f (l : L) := (w l : ℂ) * Complex.exp (Complex.I * ⟪x,l.val⟫_ℝ)
  have hw : Summable w := gaussian L hq hu
  have pw (l : L) : 0 < w l := weight_pos hq _
  have nz : (mass q L : ℂ) ≠ 0 := by exact_mod_cast (mass_pos L hq hu).ne'
  change (∑' l, f l) / (mass q L : ℂ) = 1 ↔ _
  rw [div_eq_iff nz, one_mul]
  constructor
  · intro h l
    have sf : Summable f := Summable.of_norm_bounded hw fun i => by
      simp [f, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,abs_of_pos (pw i)]
    have hf (i : L) : (f i).re = w i * Real.cos ⟪x,i.val⟫_ℝ := by
      simp [f,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re]
    have he : ∑' i, (f i).re = ∑' i, w i := by
      rw [← Complex.re_tsum sf,h,Complex.ofReal_re]; rfl
    apply (Real.cos_eq_one_iff _).mp
    by_contra hn
    have hle (i : L) : (f i).re ≤ w i := by
      rw [hf]
      exact mul_le_of_le_one_right (pw i).le (Real.cos_le_one _)
    have hl : (f l).re < w l := by
      rw [hf]
      exact mul_lt_of_lt_one_right (pw l) (lt_of_le_of_ne (Real.cos_le_one _) hn)
    exact ne_of_lt (Summable.tsum_lt_tsum hle hl (sf.hasSum.mapL Complex.reCLM).summable hw) he
  · intro h
    unfold mass
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro l
    obtain ⟨z,hz⟩ := h l
    have exp : Complex.exp (Complex.I * ⟪x,l.val⟫_ℝ) = 1 := by
      apply Complex.exp_eq_one_iff.mpr
      refine ⟨z,?_⟩
      rw [← hz]
      push_cast
      ring
    simp only [f,exp,mul_one,w]

variable [IsZLattice ℝ L] [IsZLattice ℝ K]

/-- Testing against the real periods gives the double dual lattice. -/
theorem lattice_test (hq : 0 < q) (hu : q < 1) (y : Space d) :
    y ∈ L ↔ ∀ x, phi q L x = 1 → tests x y := by
  constructor
  · exact fun hy x hx => (periods L hq hu x).mp hx ⟨y,hy⟩
  intro h
  let b := Module.Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ L
  have eq : Submodule.span ℤ (Set.range B) = L := b.ofZLatticeBasis_span ℝ L
  rw [← eq,B.mem_span_iff_repr_mem ℤ y]
  intro i
  let u := (InnerProductSpace.toDual ℝ (Space d)).symm
    (LinearMap.toContinuousLinearMap (B.coord i))
  have eval (v : Space d) : ⟪(2*Real.pi) • u,v⟫_ℝ = B.repr v i * (2*Real.pi) := by
    rw [real_inner_smul_left,mul_comm]
    unfold u
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hx : phi q L ((2*Real.pi) • u) = 1 := by
    apply (periods L hq hu _).mpr
    intro l
    exact ⟨b.repr l i, by rw [eval,show B.repr l.val i = ↑(b.repr l i) from
      b.ofZLatticeBasis_repr_apply ℝ L l i]⟩
  obtain ⟨z,hz⟩ := h _ hx
  rw [eval] at hz
  exact ⟨z,by simpa using mul_right_cancel₀ (by positivity : 2*Real.pi ≠ 0) hz⟩

lemma no_decay (hq : 0 < q) (hu : q < 1) (x : Space d) {c : ℝ}
    (decay : ∀ t : ℝ, ‖phi q L (t • x)‖ ≤ Real.exp (t*t*c)) : 0 ≤ c := by
  by_contra! hc
  obtain ⟨t,ht,h⟩ := recurrence L hq hu x (Real.exp_lt_one_iff.mpr hc)
  have b : 1 ≤ t*t := one_le_mul_of_one_le_of_one_le ht ht
  exact h.not_ge ((decay t).trans (Real.exp_le_exp.mpr (by nlinarith)))

theorem tilt_zero (hq : 0 < q) (hu : q < 1) (G : Space d ≃ₗᵢ[ℝ] Space d)
    (Q : QuadraticForm ℝ (Space d)) (ht : tilt q L K G Q) : Q = 0 := by
  have eq (x : Space d) (t : ℝ) :
      ‖phi q L (t • x)‖ = Real.exp (t*t*(-Q x/2)) * ‖phi q K (t • G x)‖ := by
    rw [ht, norm_mul,Complex.norm_exp,Complex.ofReal_re,Q.map_smul,smul_eq_mul,map_smul]
    ring_nf
  apply QuadraticMap.ext
  intro x
  have h1 : 0 ≤ -Q x / 2 := no_decay L hq hu x (by
    intro t
    rw [eq]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (bound K hq hu _))
  have h2 : 0 ≤ Q x / 2 := no_decay K hq hu (G x) (by
    intro t
    have h := bound L hq hu (t • x)
    rw [eq,show t*t*(-Q x/2) = -(t*t*(Q x/2)) by ring,Real.exp_neg] at h
    exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp h |>.trans (mul_one _).le)
  change Q x = 0
  linarith

theorem lattice_endgame (hq : 0 < q) (hu : q < 1) (G : Space d ≃ₗᵢ[ℝ] Space d)
    (Q : QuadraticForm ℝ (Space d)) (ht : tilt q L K G Q) :
    Q = 0 ∧ G '' (L : Set (Space d)) = (K : Set (Space d)) := by
  have h := tilt_zero L K hq hu G Q ht
  refine ⟨h,?_⟩
  subst Q
  have eq (x) : phi q L x = phi q K (G x) := by simpa using ht x
  have test (x y) : tests (G x) (G y) ↔ tests x y := by simp [tests,G.inner_map_map]
  ext z
  obtain ⟨y,rfl⟩ := G.surjective z
  rw [Set.mem_image]
  simp only [G.injective.eq_iff,exists_eq_right]
  change y ∈ L ↔ G y ∈ K
  rw [lattice_test L hq hu,lattice_test K hq hu]
  constructor
  · intro hy x
    obtain ⟨x,rfl⟩ := G.surjective x
    rw [← eq,test]
    exact hy x
  · intro hy x hx
    exact (test x y).mp (hy _ ((eq x).symm.trans hx))

#print axioms gaussian
#print axioms recurrence
#print axioms periods
#print axioms tilt_zero
#print axioms lattice_endgame
end
end ManyRegion.Charges
