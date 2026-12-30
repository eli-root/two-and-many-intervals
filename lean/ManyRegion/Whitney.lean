import Statement

/-! A direct reconstruction argument using rational potentials. The two graphs
share a labelled edge set, with arbitrary multiplicities. -/
namespace ManyRegion.Network
open Finset
open scoped Classical
noncomputable section

variable {V W E : Type} [Fintype V] {a b : E → V} {c d : E → W}

def differences (a b : E → V) : Set (E → ℚ) :=
  {z | ∃ x : V → ℚ, ∀ e, z e = x (a e) - x (b e)}

def hits (a b : E → V) (p : V) (e : E) := a e = p ∨ b e = p

def Three (a b : E → V) :=
  4 ≤ Fintype.card V ∧ ∀ p q : V, ∀ P : V → Prop,
    (∀ e, a e ≠ p → a e ≠ q → b e ≠ p → b e ≠ q → (P (a e) ↔ P (b e))) →
    ∀ v w, v ≠ p → v ≠ q → w ≠ p → w ≠ q → (P v ↔ P w)

lemma other (hc : 4 ≤ Fintype.card V) (p q : V) : ∃ z, z ≠ p ∧ z ≠ q := by
  by_contra! he
  have h : (univ : Finset V) ⊆ {p,q} := by
    intro z _
    simp only [mem_insert,mem_singleton]
    by_cases hz : z = p
    · exact .inl hz
    exact .inr (he z hz)
  have h' := (card_le_card h).trans (card_insert_le _ _)
  rw [card_univ,card_singleton] at h'
  omega

lemma away (hg : Three a b) (p q : V) (h : p ≠ q) :
    ∃ e, hits a b p e ∧ ¬hits a b q e := by
  obtain ⟨z,zp,zq⟩ := other hg.1 p q
  by_contra! no
  have cut := hg.2 q q (· = p) (by
    intro e ha _ hb _
    specialize no e
    unfold hits at no; tauto) p z h h zq zq
  exact zp (cut.mp rfl)

lemma flat (hg : Three a b) (p q : V) (x : V → ℚ)
    (h : ∀ e, ¬ hits a b p e → ¬ hits a b q e → x (a e) = x (b e)) :
    ∃ t, ∀ z, z ≠ p → z ≠ q → x z = t := by
  obtain ⟨z,hz,hz'⟩ := other hg.1 p q
  refine ⟨x z, fun w hw hw' => ?_⟩
  exact (hg.2 p q (fun y => x y = x z) (by
    intro e ha hb hc hd
    rw [h e (not_or.mpr ⟨ha,hc⟩) (not_or.mpr ⟨hb,hd⟩)]) z w hz hz' hw hw').mp rfl

def pin (p v : V) : ℚ := if v = p then 1 else 0

omit [Fintype V] in
lemma pin_diff (ne : ∀ e, a e ≠ b e) (p : V) (e : E) :
    pin p (a e) - pin p (b e) ≠ 0 ↔ hits a b p e := by
  have := ne e
  unfold pin hits
  split_ifs <;> grind

omit [Fintype V] in
lemma transport (hd : differences a b = differences c d) (x : V → ℚ) :
    ∃ y : W → ℚ, ∀ e, x (a e) - x (b e) = y (c e) - y (d e) := by
  have hm : (fun e => x (a e) - x (b e)) ∈ differences a b := ⟨x,fun _ => rfl⟩
  rw [hd] at hm
  exact hm

/-- Transfer the pin at p. Off its star the transferred potential must be constant.
Multiplication by it preserves differences on the deletion, forcing the scalar
on each remaining star to be the same. -/
lemma off_star (hg : Three a b) (ne : ∀ e, a e ≠ b e)
    (hd : differences a b = differences c d) (p : V) (u : W → ℚ)
    (hu : ∀ e, pin p (a e) - pin p (b e) = u (c e) - u (d e)) :
    ∃ t, ∀ e, ¬hits a b p e → u (c e) = t ∧ u (d e) = t := by
  have same (e) (he : ¬hits a b p e) : u (c e) = u (d e) :=
    sub_eq_zero.mp ((hu e).symm.trans (not_ne_iff.mp (mt (pin_diff ne p e).mp he)))
  have localValue (q : V) : ∃ r : ℚ, ∀ e, ¬hits a b p e → hits a b q e → u (c e) = r := by
    obtain ⟨v,hv⟩ := transport hd (pin q)
    obtain ⟨x,hx⟩ := transport hd.symm (fun w => u w * v w)
    have eq (e) (he : ¬hits a b p e) :
        x (a e) - x (b e) = u (c e) * (pin q (a e) - pin q (b e)) := by
      rw [← hx e,hv e,mul_sub,same e he]
    obtain ⟨t,ht⟩ := flat hg p q x (fun e hp hq => by
      apply sub_eq_zero.mp
      rw [eq e hp,not_ne_iff.mp (mt (pin_diff ne q e).mp hq),mul_zero])
    refine ⟨x q-t,fun e hp hq => ?_⟩
    have h := eq e hp
    obtain ⟨ha,hb⟩ := not_or.mp hp
    rcases hq with hq|hq
    · have hn : b e ≠ q := fun he => ne e (hq.trans he.symm)
      rw [ht _ hb hn,hq] at h
      simpa [pin,hn] using h.symm
    · have hn : a e ≠ q := fun he => ne e (he.trans hq.symm)
      rw [ht _ ha hn,hq] at h
      simp [pin,hn] at h
      linarith
  choose r hr using localValue
  obtain ⟨t,ht⟩ := flat hg p p r (fun e he _ =>
    (hr (a e) e he (.inl rfl)).symm.trans (hr (b e) e he (.inr rfl)))
  refine ⟨t,fun e he => ?_⟩
  have ha := (not_or.mp he).1
  have eq := (hr (a e) e he (.inl rfl)).trans (ht _ ha ha)
  exact ⟨eq,(same e he).symm.trans eq⟩

lemma star_match (hg : Three a b) (ne : ∀ e, a e ≠ b e)
    (hd : differences a b = differences c d) (p : V) :
    ∃ w : W, ∀ e, hits a b p e ↔ hits c d w e := by
  obtain ⟨u,hu⟩ := transport hd (pin p)
  obtain ⟨t,ht⟩ := off_star hg ne hd p u hu
  obtain ⟨q,hq,_⟩ := other hg.1 p p
  obtain ⟨e,he,_⟩ := away hg p q hq.symm
  have nz := (pin_diff ne p e).mpr he
  rw [hu e] at nz
  obtain ⟨w,hw,hw'⟩ : ∃ w, hits c d w e ∧ u w ≠ t := by
    by_cases h : u (c e) = t
    · exact ⟨d e,.inr rfl, fun h' => nz (sub_eq_zero.mpr (h.trans h'.symm))⟩
    exact ⟨c e,.inl rfl,h⟩
  have sub (f) (hf : hits c d w f) : hits a b p f := by
    by_contra h
    obtain ⟨h1,h2⟩ := ht f h
    rcases hf with rfl|rfl <;> contradiction
  have hn (f) : c f ≠ d f := by
    obtain ⟨y,hy⟩ := transport hd (pin (a f))
    intro hh
    exact (pin_diff ne (a f) f).mpr (.inl rfl) (by rw [hy,hh,sub_self])
  obtain ⟨x,hx⟩ := transport hd.symm (pin w)
  have iff (f) : x (a f) ≠ x (b f) ↔ hits c d w f := by
    rw [← sub_ne_zero,← hx, pin_diff hn]
  obtain ⟨s,hs⟩ := flat hg p p x (fun f hp _ =>
    not_ne_iff.mp (fun h => hp (sub f ((iff f).mp h))))
  have hps : x p ≠ s := by
    intro eq
    have all (v) : x v = s := by by_cases h : v = p; exact h ▸ eq; exact hs v h h
    exact (iff e).mpr hw ((all _).trans (all _).symm)
  refine ⟨w,fun f => ⟨?_,sub f⟩⟩
  intro hf
  apply (iff f).mp
  have := ne f
  rcases hf with h|h
  · rw [h,hs (b f) (by grind) (by grind)]; exact hps
  · rw [h,hs (a f) (by grind) (by grind)]; exact hps.symm

/-- The full rational difference space of a rigid labelled graph identifies
all incidences among competitors without isolated vertices. -/
theorem rigid_graph (hg : Three a b) (ne : ∀ e, a e ≠ b e)
    (hd : differences a b = differences c d) (used : ∀ w, ∃ e, hits c d w e) :
    ∃ g : V ≃ W, ∀ e, (g (a e) = c e ∧ g (b e) = d e) ∨
                         (g (a e) = d e ∧ g (b e) = c e) := by
  choose g h using star_match hg ne hd
  have inj : Function.Injective g := by
    intro p q he
    by_contra hp
    obtain ⟨e,hp',hq⟩ := away hg p q hp
    exact hq ((h q e).mpr (he ▸ (h p e).mp hp'))
  have edge (e) : (g (a e) = c e ∧ g (b e) = d e) ∨
      (g (a e) = d e ∧ g (b e) = c e) := by
    have h1 := (h (a e) e).mp (.inl rfl)
    have h2 := (h (b e) e).mp (.inr rfl)
    have h3 := inj.ne (ne e)
    unfold hits at *
    grind
  have sur : Function.Surjective g := by
    intro w
    obtain ⟨e,he⟩ := used w
    have := edge e
    unfold hits at he
    by_cases h' : g (a e) = w
    · exact ⟨_,h'⟩
    exact ⟨b e,by grind⟩
  exact ⟨Equiv.ofBijective g ⟨inj,sur⟩,edge⟩

#print axioms rigid_graph
end
end ManyRegion.Network
