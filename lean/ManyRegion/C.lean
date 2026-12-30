import Statement

namespace ManyRegion.Sheets
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n]

def chi (h : ℝ) (u : Kernel n) := (∑ d, u d) + h*u 0

lemma conv_total (u v : Kernel n) : (∑ d, conv u v d) = (∑ i, u i) * ∑ j, v j := by
  unfold conv
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  exact congrArg (u i * ·) (Equiv.sum_comp (Equiv.subRight i) v)

lemma character (h : ℝ) (u v : Kernel n) (hv : ∀ x, v (-x) = v x) :
    chi h (star h u v) = chi h u * chi h v := by
  have h0 : conv u v 0 = ∑ x, u x * v x := by simp [conv,hv]
  unfold chi star
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, conv_total,h0]
  ring

lemma delta_unit (h : ℝ) (v : Kernel n) : star h (e 0) v = (1+h) • v := by
  ext d
  have h0 : (e 0 : Kernel n) 0 = 1 := by simp [e]
  have h1 : conv (e 0) v d = v d := by simp [conv,e]
  rw [star,h0,h1,Pi.smul_apply,smul_eq_mul]
  by_cases hd : d = 0 <;> simp [e,hd] <;> ring

lemma chi_target {a j : ℕ} [NeZero (2*a)] (hj : 0 < j) (ha : j < a) (h : ℝ) :
    chi h (e j - 2 • e a : Kernel (2*a)) = 0 := by
  have hm : (j : ZMod (2*a)) ≠ 0 := by
    intro hh
    have := ZMod.val_natCast_of_lt (show j < 2*a by omega)
    rw [hh, ZMod.val_zero] at this
    omega
  have ham : (a : ZMod (2*a)) ≠ 0 := by
    intro hh
    have := ZMod.val_natCast_of_lt (show a < 2*a by omega)
    rw [hh, ZMod.val_zero] at this
    omega
  have ha' : -(a : ZMod (2*a)) = a := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have hj' : (j : ZMod (2*a)) ≠ -j := by
    intro he
    have h0 := eq_neg_iff_add_eq_zero.mp he
    rw [← Nat.cast_add] at h0
    have := ZMod.val_natCast_of_lt (show j+j < 2*a by omega)
    rw [h0, ZMod.val_zero] at this
    omega
  have one : ∑ i : ZMod (2*a), e a i = 1 := by simp [e,ha']
  have two : ∑ i : ZMod (2*a), e j i = 2 := by
    have he (i : ZMod (2*a)) : e j i =
        (if i = j then (1:ℝ) else 0) + (if i = -j then 1 else 0) := by
      unfold e; split_ifs <;> grind
    simp_rw [he,sum_add_distrib]
    simp
    norm_num
  simp only [chi,Pi.sub_apply, Pi.smul_apply,sum_sub_distrib, ← smul_sum, one,two]
  simp [e,Ne.symm hm,Ne.symm ham,hm,ham]

/- Product step. No associativity and no unit are needed. -/
section Goursat
variable {I : Type} [Fintype I] (V : I → Type)
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]

def SimpleFactor {W : Type} [AddCommGroup W] [Module ℝ W] (m : W → W → W) : Prop :=
  (∃ x y, m x y ≠ 0) ∧
  ∀ L : Submodule ℝ W, (∀ x ∈ L, ∀ y, m x y ∈ L) →
    (∃ x ∈ L, x ≠ 0) → L = ⊤

variable (op : ∀ i, V i → V i → V i) (J : Submodule ℝ (∀ i, V i))

def projected (i : I) (s : Finset I) : Submodule ℝ (V i) where
  carrier := {x | ∃ f ∈ J, (∀ j ∈ s, f j = 0) ∧ f i = x}
  add_mem' := by
    rintro _ _ ⟨f,hf,hs,rfl⟩ ⟨g,hg,ht,rfl⟩
    exact ⟨f+g,J.add_mem hf hg,fun j hj => by simp [hs j hj,ht j hj],rfl⟩
  zero_mem' := ⟨0,J.zero_mem,fun _ _ => rfl,rfl⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,hs,rfl⟩
    exact ⟨c • f,J.smul_mem _ hf,fun j hj => by simp [hs j hj],rfl⟩

/-- A subalgebra surjecting onto simple factors is the product if it can
distinguish each pair by vanishing on just one of them. -/
theorem subdirect (simple : ∀ i, SimpleFactor (op i))
    (z : ∀ i x, op i 0 x = 0 ∧ op i x 0 = 0)
    (closed : ∀ f ∈ J, ∀ g ∈ J, (fun i => op i (f i) (g i)) ∈ J)
    (onto : ∀ i (x : V i), ∃ f ∈ J, f i = x)
    (sep : ∀ i j, i ≠ j → ∃ f ∈ J, f j = 0 ∧ f i ≠ 0) : J = ⊤ := by
  have ideal (i : I) (s : Finset I) (f) (hf : f ∈ J)
      (hs : ∀ j ∈ s, f j = 0) (h : f i ≠ 0) : projected V J i s = ⊤ := by
    apply (simple i).2 (projected V J i s) _ ⟨_,⟨f,hf,hs,rfl⟩,h⟩
    rintro x ⟨g,hg,hu,rfl⟩ y
    obtain ⟨b,hb,rfl⟩ := onto i y
    exact ⟨_,closed g hg b hb,fun j hj => by rw [hu j hj]; exact (z j _).1,rfl⟩
  have isolate (i : I) (s : Finset I) (h : i ∉ s) : projected V J i s = ⊤ := by
    induction s using Finset.induction_on with
    | empty =>
      apply eq_top_iff.mpr
      intro x _
      obtain ⟨f,hf,he⟩ := onto i x
      exact ⟨f,hf,by simp,he⟩
    | @insert j s hj ih =>
      simp only [mem_insert,not_or] at h
      obtain ⟨p,hp,hpj,hpi⟩ := sep i j h.1
      have hj' := ideal i {j} p hp (by simpa) hpi
      obtain ⟨x,y,hn⟩ := (simple i).1
      obtain ⟨f,hf,hs,hx⟩ : x ∈ projected V J i s := by rw [ih h.2]; trivial
      obtain ⟨g,hg,ht,hy⟩ : y ∈ projected V J i {j} := by rw [hj']; trivial
      apply ideal _ _ _ (closed f hf g hg)
      · intro l hl
        rcases mem_insert.mp hl with rfl|hl
        · rw [ht _ (mem_singleton_self _)]; exact (z _ _).2
        · rw [hs l hl]; exact (z _ _).1
      · simpa [hx,hy] using hn
  apply eq_top_iff.mpr
  intro x _
  have single (i : I) : Pi.single i (x i) ∈ J := by
    obtain ⟨f,hf,hs,hi⟩ : x i ∈ projected V J i (univ.erase i) := by
      rw [isolate i _ (notMem_erase _ _)]; trivial
    have he : f = Pi.single i (x i) := by
      funext j
      by_cases h : j = i
      · subst j; simpa
      · rw [Pi.single_eq_of_ne h]; exact hs j (by simp [h])
    rwa [← he]
  have eq : (∑ i, Pi.single i (x i)) = x := by
    funext j
    rw [show (∑ i, Pi.single i (x i)) j = ∑ i, Pi.single i (x i) j from (map_sum (Pi.evalAddMonoidHom V j) _ _)]
    exact Fintype.sum_pi_single j x
  rw [← eq]
  exact J.sum_mem (t := univ) (f := fun i => Pi.single i (x i)) (fun i _ => single i)

end Goursat

#print axioms character
#print axioms delta_unit
#print axioms chi_target
#print axioms subdirect
end
end ManyRegion.Sheets
