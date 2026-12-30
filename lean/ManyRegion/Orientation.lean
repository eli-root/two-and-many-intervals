import Statement
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open Finset
open scoped Classical

namespace ManyRegion.Lift

/- Each requester nominates two edges. Choose one per requester, injectively,
using every edge nominated twice. Dummy places absorb the remaining edges. -/
private theorem allocate {I E : Type} [Fintype I] [Fintype E]
    (t : I → Finset E) (two : ∀ i, #(t i) = 2)
    (bound : ∀ e, #{i | e ∈ t i} ≤ 2) :
    ∃ f : I → E, Function.Injective f ∧ (∀ i, f i ∈ t i) ∧
      ∀ i j e, i ≠ j → e ∈ t i → e ∈ t j → ∃ k, f k = e := by
  let r := fun (i : I) (e : E) => e ∈ t i
  have count (s : Finset I) (u : Finset E) (h : ∀ i ∈ s, t i ⊆ u) : #s ≤ #u := by
    have m := card_mul_le_card_mul r (s := s) (t := u) (m := 2) (n := 2)
      (fun i hi => by
        rw [← two i]
        exact card_le_card fun e he => mem_filter.mpr ⟨h i hi he, he⟩)
      (fun e _ => le_trans (card_le_card (fun i hi =>
        mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2⟩)) (bound e))
    omega
  have hi : Fintype.card I ≤ Fintype.card E := by
    simpa using count univ univ (fun _ _ => subset_univ _)
  let D := Fin (Fintype.card E - Fintype.card I)
  let full := fun e => #{i | e ∈ t i} = 2
  let u : E → Finset (I ⊕ D) := fun e =>
    univ.filter (Sum.elim (fun i => e ∈ t i) (fun _ => ¬ full e))
  have hall (s : Finset E) : #s ≤ #(s.biUnion u) := by
    let R := (univ : Finset I).filter fun i => ∃ e ∈ s, e ∈ t i
    have rin : R.image (Sum.inl : I → I ⊕ D) ⊆ s.biUnion u := by
      intro x hx
      obtain ⟨i, hi', rfl⟩ := mem_image.mp hx
      obtain ⟨e, he, hit⟩ := (mem_filter.mp hi').2
      exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ _, hit⟩⟩
    by_cases h : ∀ e ∈ s, full e
    · have m := card_mul_le_card_mul (fun e i => e ∈ t i) (s := s) (t := R)
        (m := 2) (n := 2) (fun e he => by
          rw [← show #{i | e ∈ t i} = 2 from h e he]
          apply card_le_card
          exact fun i hi' => mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_univ _, e, he, (mem_filter.mp hi').2⟩, (mem_filter.mp hi').2⟩)
        (fun i _ => by
          rw [← two i]
          exact card_le_card fun _ h' => (mem_filter.mp h').2)
      have b := card_le_card rin
      rw [card_image_of_injective _ Sum.inl_injective] at b
      omega
    · push Not at h
      obtain ⟨e, he, he'⟩ := h
      have dsub : (univ : Finset D).image (Sum.inr : D → I ⊕ D) ⊆ s.biUnion u := by
        intro y hy
        obtain ⟨z, _, rfl⟩ := mem_image.mp hy
        exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ _, he'⟩⟩
      have b := card_le_card (union_subset rin dsub)
      rw [card_union_of_disjoint (by simp [Finset.disjoint_left]), card_image_of_injective _
        Sum.inl_injective, card_image_of_injective _ Sum.inr_injective, card_univ] at b
      have m := count Rᶜ sᶜ (by
        intro i hi' a ha
        exact mem_compl.mpr fun h' => mem_compl.mp hi'
          (mem_filter.mpr ⟨mem_univ _, a, h', ha⟩))
      rw [card_compl, card_compl] at m
      have ds : Fintype.card D = Fintype.card E - Fintype.card I := Fintype.card_fin _
      have := s.card_le_univ
      omega
  obtain ⟨g, gi, gu⟩ := (all_card_le_biUnion_card_iff_existsInjective' u).mp hall
  have gb : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨gi, by rw [Fintype.card_sum, show Fintype.card D = _ from Fintype.card_fin
      (Fintype.card E - Fintype.card I)]; omega⟩
  let b := Equiv.ofBijective g gb
  refine ⟨fun i => b.symm (.inl i), b.symm.injective.comp Sum.inl_injective, ?_, ?_⟩
  · intro i
    have h : b (b.symm (.inl i)) ∈ u (b.symm (.inl i)) := gu _
    rw [Equiv.apply_symm_apply] at h
    exact (mem_filter.mp h).2
  · intro i j e hij he hj
    have hf : full e := by
      apply le_antisymm (bound e)
      have p : ({i,j} : Finset I) ⊆ ({k | e ∈ t k} : Finset I) := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        exact mem_filter.mpr ⟨mem_univ _, by rcases hk with rfl|rfl <;> assumption⟩
      simpa [hij] using card_le_card p
    have h : b e ∈ u e := gu e
    cases hb : b e with
    | inl k => exact ⟨k, b.symm_apply_eq.mpr hb.symm⟩
    | inr k => rw [hb] at h; exact False.elim ((show ¬ full e from (mem_filter.mp h).2) hf)

variable {V E : Type} [Fintype V] [Fintype E]

def incident (a b : E → V) (v : V) (e : E) : Prop := v = a e ∨ v = b e

/-- Orient the chords so vertices with at least two chords see both directions. -/
theorem orient (a b : E → V) (ne : ∀ e, a e ≠ b e) (T : Finset E) :
    ∃ c d : E → V, (∀ e, (c e = a e ∧ d e = b e) ∨ (c e = b e ∧ d e = a e)) ∧
    ∀ v, 2 ≤ #{e | e ∉ T ∧ incident a b v e} →
      (∃ e ∉ T, v = c e) ∧ (∃ e ∉ T, v = d e) := by
  let R (v : V) := univ.filter fun e => e ∉ T ∧ incident a b v e
  let I := {v // 2 ≤ #(R v)}
  have pick (i : I) : ∃ s ⊆ R i.val, #s = 2 := exists_subset_card_eq i.property
  choose t ht two using pick
  have inc (i : I) (e : E) (h : e ∈ t i) : e ∉ T ∧ incident a b i.val e :=
    (mem_filter.mp (ht i h)).2
  have bound (e : E) : #{i | e ∈ t i} ≤ 2 := by
    let s := (univ : Finset I).filter fun i => e ∈ t i
    have h : s.image Subtype.val ⊆ {a e, b e} := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      simpa using (show i.val = a e ∨ i.val = b e from (inc i e (mem_filter.mp hi).2).2)
    have m := card_le_card h
    rwa [card_image_of_injective _ Subtype.val_injective, card_pair (ne e)] at m
  obtain ⟨f, fi, ft, cover⟩ := allocate t two bound
  let C (e : E) := (∃ i, f i = e ∧ i.val = a e) ∨
    (¬ (∃ i, f i = e)) ∧ ¬ ∃ i, e ∈ t i ∧ i.val = a e
  let c := fun e => if C e then a e else b e
  let d := fun e => if C e then b e else a e
  have cd (e : E) : (c e = a e ∧ d e = b e) ∨ (c e = b e ∧ d e = a e) := by
    unfold c d
    split <;> simp
  have assigned (i : I) : i.val = c (f i) := by
    rcases (inc i _ (ft i)).2 with h|h
    · exact h.trans (ite_eq_left (show C (f i) from .inl ⟨i,rfl,h⟩)).symm
    · have hn : ¬ C (f i) := by
        rintro (⟨j,hj,hj'⟩|⟨hg,_⟩)
        · rw [fi hj, h] at hj'
          exact ne _ hj'.symm
        · exact hg ⟨i,rfl⟩
      exact h.trans (ite_eq_right hn).symm
  refine ⟨c,d,cd,?_⟩
  intro v hv
  let i : I := ⟨v,hv⟩
  refine ⟨⟨f i, (inc i _ (ft i)).1, assigned i⟩, ?_⟩
  obtain ⟨e, he, hne⟩ := exists_mem_ne (show 1 < #(t i) by rw [two]; decide) (f i)
  refine ⟨e,(inc i e he).1,?_⟩
  change i.val = d e
  by_cases h : ∃ j, f j = e
  · obtain ⟨j,rfl⟩ := h
    have nd : i.val ≠ c (f j) := fun h' => hne (congrArg f
      (Subtype.ext ((assigned j).trans h'.symm)))
    have h' := (inc i _ he).2
    unfold incident at h'
    rcases cd (f j) with h''|h'' <;> grind
  · rcases (inc i e he).2 with hi|hi
    · have hn : ¬ C e := by
        rintro (⟨j,hj,_⟩|⟨_,no⟩)
        · exact h ⟨j,hj⟩
        · exact no ⟨i,he,hi⟩
      exact hi.trans (ite_eq_right hn).symm
    · have hy : C e := by
        refine Or.inr ⟨h, ?_⟩
        rintro ⟨j,hj,hj'⟩
        exact h (cover i j e (by rintro rfl; exact ne e (hj'.symm.trans hi)) he hj)
      exact hi.trans (ite_eq_left hy).symm

end ManyRegion.Lift
