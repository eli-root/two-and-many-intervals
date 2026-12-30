import ManyRegion.Orientation

namespace ManyRegion.Lift
open Finset
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E]

def Connected (a b : E → V) (T : Finset E) :=
  ∀ P : V → Prop, (∀ e ∈ T, P (a e) ↔ P (b e)) → ∀ v w, P v ↔ P w

noncomputable def inside (a b : E → V) (T : Finset E) (s : Finset V) :=
  T.filter fun e => a e ∈ s ∧ b e ∈ s

def Forest (a b : E → V) (T : Finset E) :=
  ∀ s : Finset V, s.Nonempty → #(inside a b T s) < #s

variable {a b : E → V} {T : Finset E}

omit [Fintype V] [Fintype E] in
lemma grow (ht : Forest a b T) {P : V → Prop} (hp : ∀ e ∈ T, P (a e) ↔ P (b e))
    {e} (he : ¬ (P (a e) ↔ P (b e))) : Forest a b (insert e T) := by
  intro s hs
  by_cases he' : a e ∈ s ∧ b e ∈ s
  · let u := s.filter P
    let w := s.filter fun x => ¬ P x
    have hu : u.Nonempty := by
      by_cases ha : P (a e)
      · exact ⟨a e, mem_filter.mpr ⟨he'.1, ha⟩⟩
      · exact ⟨b e, mem_filter.mpr ⟨he'.2, by tauto⟩⟩
    have hw : w.Nonempty := by
      by_cases ha : P (a e)
      · exact ⟨b e, mem_filter.mpr ⟨he'.2, by tauto⟩⟩
      · exact ⟨a e, mem_filter.mpr ⟨he'.1, ha⟩⟩
    have sub : inside a b (insert e T) s ⊆ insert e (inside a b T u ∪ inside a b T w) := by
      intro f hf
      simp only [inside, u, w, mem_filter, mem_insert, mem_union] at *
      rcases hf with ⟨h|h, hs'⟩
      · exact Or.inl h
      · specialize hp f h
        tauto
    have h := (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) 1))
    have hcard : #u + #w = #s := card_filter_add_card_filter_not P
    have := ht u hu
    have := ht w hw
    omega
  · exact lt_of_le_of_lt (card_le_card (show inside a b (insert e T) s ⊆ inside a b T s by
      intro f hf
      simp only [inside,mem_filter,mem_insert] at *
      grind)) (ht s hs)

omit [Fintype V] in
theorem spanning (hc : Connected a b univ) : ∃ T, Forest a b T ∧ Connected a b T := by
  let L := (univ : Finset (Finset E)).filter (Forest a b)
  have h : (∅ : Finset E) ∈ L := mem_filter.mpr ⟨mem_univ _, fun s hs => by
    simpa [inside] using card_pos.mpr hs⟩
  obtain ⟨T,hm,hmax⟩ := exists_max_image L card ⟨_,h⟩
  have ht := (mem_filter.mp hm).2
  refine ⟨T, ht, fun P hp => hc P ?_⟩
  intro e _
  by_contra he
  have hn : e ∉ T := fun h => he (hp e h)
  have hh := hmax (insert e T) (mem_filter.mpr ⟨mem_univ _, grow ht hp he⟩)
  rw [card_insert_of_notMem hn] at hh
  omega

omit [Fintype V] [Fintype E] in
private lemma degreeSum (ht : Forest a b T) (s D : Finset V) (hs : s.Nonempty)
    (sep : ∀ e ∈ T, a e ∉ D → b e ∉ D → (a e ∈ s ↔ b e ∈ s))
    (dis : ∀ x ∈ s, x ∉ D) :
    (∑ v ∈ s, #(T.filter (incident a b v))) + 2 ≤ 2 * #s + #D := by
  have hsum : (∑ v ∈ s, #(T.filter (incident a b v))) ≤
      #(inside a b T s) + #(inside a b T (s ∪ D)) := by
    rw [show (∑ v ∈ s, #(T.filter (incident a b v))) =
        ∑ e ∈ T, #(s.filter fun v => incident a b v e)
        from sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (incident a b),
        inside, inside]
    have boole (p : E → Prop) [DecidablePred p] : #(T.filter p) = ∑ e ∈ T, if p e then 1 else 0 := by simp
    conv_rhs => rw [boole, boole, ← sum_add_distrib]
    apply sum_le_sum
    intro e he
    have sub : (s.filter fun v => incident a b v e) ⊆ {a e,b e} := by
      intro x hx
      simpa only [mem_insert, mem_singleton, incident] using (mem_filter.mp hx).2
    have both : #(s.filter fun v => incident a b v e) ≤ 2 := (card_le_card sub).trans (by simpa using card_insert_le (a e) {b e})
    have ha := fun h : a e ∈ s => dis _ h
    have hb := fun h : b e ∈ s => dis _ h
    have left (h : a e ∉ s) : #(s.filter fun v => incident a b v e) ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨_,h₁⟩ := mem_filter.mp hx
      obtain ⟨_,h₂⟩ := mem_filter.mp hy
      unfold incident at h₁ h₂
      grind
    have right (h : b e ∉ s) : #(s.filter fun v => incident a b v e) ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨_,h₁⟩ := mem_filter.mp hx
      obtain ⟨_,h₂⟩ := mem_filter.mp hy
      unfold incident at h₁ h₂
      grind
    have zero (h : a e ∉ s) (k : b e ∉ s) :
        (s.filter fun v => incident a b v e) = ∅ := by
      ext
      simp only [notMem_empty,iff_false]
      intro hx
      obtain ⟨_,h₁⟩ := mem_filter.mp hx
      unfold incident at h₁
      grind
    specialize sep e he
    by_cases x : a e ∈ s
    · by_cases y : b e ∈ s
      · simpa [x,y] using both
      · have : b e ∈ D := by by_contra hn; exact y ((sep (ha x) hn).mp x)
        simpa [x,y,this] using right y
    · by_cases y : b e ∈ s
      · have : a e ∈ D := by by_contra hn; exact x ((sep hn (hb y)).mpr y)
        simpa [x,y,this] using left x
      · rw [zero x y, card_empty]
        exact Nat.zero_le _
  have h1 := ht s hs
  have h2 := ht (s ∪ D) (hs.mono subset_union_left)
  have h3 := card_union_le s D
  omega

/- A surviving nonempty cut side in a tree after deleting at most k vertices
contains a vertex with at most k tree edges, for k = 1 or 2. -/
omit [Fintype V] in
lemma escape (ht : Forest a b T) (deg : ∀ v, 3 ≤ #{e | incident a b v e})
    (s D : Finset V) (hs : s.Nonempty)
    (sep : ∀ e ∈ T, a e ∉ D → b e ∉ D → (a e ∈ s ↔ b e ∈ s))
    (dis : ∀ x ∈ s, x ∉ D) (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 2) (hd : #D ≤ k) :
    ∃ v ∈ s, 3 - k ≤ #{e | e ∉ T ∧ incident a b v e} := by
  have ds := degreeSum ht s D hs sep dis
  have h : ∃ v ∈ s, #(T.filter (incident a b v)) ≤ k := by
    by_contra! hn
    have lower : #s * (k+1) ≤ ∑ v ∈ s, #(T.filter (incident a b v)) := by
      simpa using sum_le_sum (s := s) (f := fun _ => k+1)
        (g := fun v => #(T.filter (incident a b v))) hn
    have := card_pos.mpr hs
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl <;> omega
  obtain ⟨v,hv,hk⟩ := h
  refine ⟨v,hv,?_⟩
  have bnd : (univ.filter (incident a b v)) ⊆
      T.filter (incident a b v) ∪ (univ.filter fun e => e ∉ T ∧ incident a b v e) := by
    intro e he
    simp only [mem_filter, mem_union,mem_univ] at *
    tauto
  have := (deg v).trans ((card_le_card bnd).trans (card_union_le _ _))
  omega

end ManyRegion.Lift
