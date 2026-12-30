import ManyRegion.Tree

namespace ManyRegion.Lift
open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {a b : E → V} {T : Finset E}

structure Ready (a b : E → V) (T : Finset E) : Prop where
  forest : Forest a b T
  ne : ∀ e, a e ≠ b e
  conn : Connected a b T
  deg : ∀ v, 3 ≤ #{e | incident a b v e}
  dirs : ∀ v, 2 ≤ #{e | e ∉ T ∧ incident a b v e} →
      (∃ e ∉ T, v = a e) ∧ (∃ e ∉ T, v = b e)

/-- A cut in a damaged layer can be followed to a chord. -/
private lemma exitCut (r : Ready a b T) (P : V → Prop) (D : Finset V)
    (hp : ∀ e ∈ T, a e ∉ D → b e ∉ D → (P (a e) ↔ P (b e)))
    (v : V) (hv : v ∉ D) (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 2) (hd : #D ≤ k) :
    ∃ w, w ∉ D ∧ (P v ↔ P w) ∧ 3 - k ≤ #{e | e ∉ T ∧ incident a b w e} := by
  let s := univ.filter fun w => w ∉ D ∧ (P v ↔ P w)
  have spec (x) : x ∈ s ↔ x ∉ D ∧ (P v ↔ P x) := by simp [s]
  obtain ⟨w,hw,hw'⟩ := escape r.forest r.deg s D
    ⟨v,(spec v).mpr ⟨hv,.rfl⟩⟩ (fun e he ha hb => by
      rw [spec, spec, hp e he ha hb]; tauto) (fun x hx => ((spec x).mp hx).1) k lo hi hd
  exact ⟨w, ((spec w).mp hw).1, ((spec w).mp hw).2, hw'⟩

variable {n : ℕ}
open Fin.CommRing
local notation "I" => Fin (n + 4)

private lemma nonzero {k : ℕ} (lo : 0 < k) (hi : k < n+4) : (Nat.cast k : I) ≠ 0 := by
  intro h
  have := Fin.val_cast_of_lt hi
  rw [h, Fin.val_zero] at this
  omega

private lemma neighbours (i : I) : i+1 ≠ i ∧ i-1 ≠ i ∧ i+1 ≠ i-1 := by
  have h : (1 : I) ≠ 0 := by simp
  have h' : (1 : I) + 1 ≠ 0 := by
    simpa only [Nat.cast_succ,Nat.cast_one,Nat.cast_zero,zero_add] using (nonzero (n := n) (k := 2) (by decide) (by omega))
  refine ⟨fun e => h (add_left_cancel (e.trans (add_zero _).symm)), ?_, ?_⟩
  · exact fun e => h (sub_eq_self.mp e)
  · intro e
    have m := congrArg (· + 1) e
    rw [sub_add_cancel,add_assoc] at m
    exact h' (add_left_cancel (m.trans (add_zero _).symm))

private lemma around (p : I) (R : I → Prop)
    (step : ∀ i, i ≠ p → i + 1 ≠ p → (R i ↔ R (i+1))) :
    ∀ i, i ≠ p → (R i ↔ R (p+1)) := by
  have loop (k : ℕ) (hk : k < n+4) (hl : 0 < k) : R (p + (Nat.cast k : I)) ↔ R (p+1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases ho : k = 0
      · simp [ho]
      have h := ih (by omega) (by omega)
      rw [Nat.cast_succ, ← add_assoc]
      refine Iff.trans (step _ ?_ ?_).symm h
      · intro e
        exact nonzero (by omega) (show k < n+4 by omega) (add_left_cancel (e.trans (add_zero _).symm))
      · rw [add_assoc, ← Nat.cast_succ]
        intro e
        exact nonzero (by omega) hk (add_left_cancel (e.trans (add_zero _).symm))
  intro i hi
  have h := loop (i-p).val (i-p).isLt (by
    have hn : i-p ≠ 0 := sub_ne_zero.mpr hi
    exact Nat.pos_of_ne_zero (fun hh => hn (Fin.ext hh)))
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at h

/-- Tree edges stay in a layer. All other edges run from i to i+1. -/
theorem afterCuts (r : Ready a b T) (p q : I × V) (P : I → V → Prop)
    (edge : ∀ i e, let j := if e ∈ T then i else i+1
                   (i,a e) ≠ p → (i,a e) ≠ q → (j,b e) ≠ p → (j,b e) ≠ q →
                   (P i (a e) ↔ P j (b e))) :
    ∀ i v j w, (i,v) ≠ p → (i,v) ≠ q → (j,w) ≠ p → (j,w) ≠ q → (P i v ↔ P j w) := by
  let D (i : I) := univ.filter fun v => (i,v) = p ∨ (i,v) = q
  let good (i : I) := i ≠ p.1 ∧ i ≠ q.1
  have live (i : I) (v : V) : v ∉ D i ↔ (i,v) ≠ p ∧ (i,v) ≠ q := by simp [D]
  have ok {i} (h : good i) (x) : x ∉ D i := (live i x).mpr
    ⟨fun e => h.1 (congrArg Prod.fst e), fun e => h.2 (congrArg Prod.fst e)⟩
  have same (i : I) (e) (he : e ∈ T) (ha : a e ∉ D i) (hb : b e ∉ D i) :
      P i (a e) ↔ P i (b e) := by
    have h := edge i e
    simp only [he, ↓reduceIte] at h
    exact h ((live ..).mp ha).1 ((live ..).mp ha).2 ((live ..).mp hb).1 ((live ..).mp hb).2
  have next (i : I) (e) (he : e ∉ T) (ha : a e ∉ D i) (hb : b e ∉ D (i+1)) :
      P i (a e) ↔ P (i+1) (b e) := by
    have h := edge i e
    simp only [he, ↓reduceIte] at h
    exact h ((live ..).mp ha).1 ((live ..).mp ha).2 ((live ..).mp hb).1 ((live ..).mp hb).2
  have flat {i} (h : good i) := r.conn (P i) (fun e he => same i e he (ok h _) (ok h _))
  have one {i} (h : i ≠ p.1 ∨ i ≠ q.1) : #(D i) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    simp only [D,mem_filter,Prod.ext_iff] at hx hy
    grind
  have links (i v) (hv : v ∉ D i) (hi : i ≠ p.1 ∨ i ≠ q.1) :
      (good (i+1) → ∀ w, P i v ↔ P (i+1) w) ∧
      (good (i-1) → ∀ w, P i v ↔ P (i-1) w) := by
    obtain ⟨z,hz,hp,hn⟩ := exitCut r (P i) (D i) (same i) v hv 1 le_rfl (by decide) (one hi)
    obtain ⟨⟨e,he,rfl⟩,⟨f,hf,hz'⟩⟩ := r.dirs z hn
    constructor
    · intro g w
      exact hp.trans ((next i e he hz (ok g _)).trans (flat g _ _))
    · intro g w
      rw [hz'] at hp hz
      have h := next (i-1) f hf (ok g _) (by rwa [sub_add_cancel])
      rw [sub_add_cancel] at h
      exact hp.trans (h.symm.trans (flat g _ _))
  obtain ⟨e,he⟩ := (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (r.deg q.2)))
  obtain ⟨z,hz⟩ : ∃ z, z ≠ q.2 := by
    by_contra! hh
    exact r.ne e ((hh _).trans (hh _).symm)
  have rep {i} (h : i ≠ p.1) : z ∉ D i := by
    rw [live]; simp only [ne_eq,Prod.ext_iff]; tauto
  have base := around p.1 (fun i => P i z) (by
    intro i hi hj
    by_cases g : good (i+1)
    · exact (links i z (rep hi) (.inl hi)).1 g z
    have gi : good i := ⟨hi, by have := (neighbours i).1; unfold good at g; grind⟩
    have h := (links (i+1) z (rep hj) (.inl hj)).2 (by rwa [add_sub_cancel_right]) z
    rw [add_sub_cancel_right] at h
    exact h.symm)
  have safe {i} (g : good i) (v) : P i v ↔ P (p.1+1) z :=
    (flat g v z).trans (base i g.1)
  have allLive (i v) (hv : v ∉ D i) : P i v ↔ P (p.1+1) z := by
    by_cases g : good i
    · exact safe g v
    obtain ⟨h1,h2,h3⟩ := neighbours i
    by_cases hi : i ≠ p.1 ∨ i ≠ q.1
    · have h := links i v hv hi
      by_cases gn : good (i+1)
      · exact (h.1 gn v).trans (safe gn _)
      have gp : good (i-1) := by unfold good at *; grind
      exact (h.2 gp v).trans (safe gp _)
    have two : #(D i) ≤ 2 := by
      have sub : D i ⊆ {p.2,q.2} := by
        intro x hx
        simp only [D,mem_filter,Prod.ext_iff] at hx
        simp only [mem_insert,mem_singleton]; tauto
      exact (card_le_card sub).trans (by simpa using card_insert_le p.2 {q.2})
    obtain ⟨u,hu,hpu,hn⟩ := exitCut r (P i) (D i) (same i) v hv 2 (by decide) le_rfl two
    obtain ⟨f,hf⟩ := card_pos.mp hn
    obtain ⟨hf',hff⟩ := (mem_filter.mp hf).2
    apply hpu.trans
    rcases hff with rfl | rfl
    · have gn : good (i+1) := by unfold good; grind
      exact (next i f hf' hu (ok gn _)).trans (safe gn _)
    · have gp : good (i-1) := by unfold good; grind
      have h := next (i-1) f hf' (ok gp _) (by rwa [sub_add_cancel])
      rw [sub_add_cancel] at h
      exact h.symm.trans (safe gp _)
  exact fun i v j w h k l m => (allLive i v ((live ..).mpr ⟨h,k⟩)).trans
    (allLive j w ((live ..).mpr ⟨l,m⟩)).symm

end ManyRegion.Lift
