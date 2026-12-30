import ManyRegion.Cover

namespace ManyRegion
open Finset
open scoped Classical
namespace Lift

variable {S : Signature} {V E : Type}

def piece (G : Diagram S V E) (P : V → Prop) (Q : E → Prop)
    (h : ∀ v e, incident G.a G.b v e → (P v ↔ Q e)) :
    Diagram S (Subtype P) (Subtype Q) where
  tag v := G.tag v.val
  col e := G.col e.val
  a e := ⟨G.a e.val, (h _ _ (.inl rfl)).mpr e.property⟩
  b e := ⟨G.b e.val, (h _ _ (.inr rfl)).mpr e.property⟩
  ne e he := G.ne _ (congrArg Subtype.val he)
  port v x := ⟨G.port v.val x, (h _ _ ((G.ends _ _).mp ⟨x,rfl⟩)).mp v.property⟩
  colour v x := G.colour v.val x
  ends v e := by
    simp only [Subtype.ext_iff]
    exact G.ends v.val e.val

variable [Fintype V] [Fintype E]

theorem factor (G : Diagram S V E) (P : V → Prop) (Q : E → Prop)
    (h : ∀ v e, incident G.a G.b v e → (P v ↔ Q e)) (U : Family S) :
    contract U G = contract U (piece G P Q h) *
      contract U (piece G (fun v => ¬ P v) (fun e => ¬ Q e)
        (fun v e he => not_congr (h v e he))) := by
  let H := piece G P Q h
  let K := piece G (fun v => ¬ P v) (fun e => ¬ Q e) (fun v e he => not_congr (h v e he))
  let r : State G ≃ State H × State K := Equiv.piEquivPiSubtypeProd Q (fun e => Fin (S.dim (G.col e)))
  let _ : DecidableEq (Subtype Q) := fun _ _ => Classical.propDecidable _
  let _ : DecidableEq {e // ¬ Q e} := fun _ _ => Classical.propDecidable _
  unfold contract
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv r
  intro i
  exact (Fintype.prod_subtype_mul_prod_subtype P (fun v => localWeight U G v i)).symm

private theorem all_cases {U W : Family S} (rigid : RigidEq U W) (n : ℕ) :
    ∀ (V E : Type) [Fintype V] [Fintype E] (G : Diagram S V E),
      Fintype.card V < n → contract U G = contract W G := by
  induction n with
  | zero => intro V E _ _ G h; omega
  | succ n ih =>
    intro V E _ _ G h
    cases isEmpty_or_nonempty V with
    | inl hv => simp [contract]
    | inr hv =>
      by_cases hc : Connected G.a G.b univ
      · exact connected_case G hc rigid
      unfold Connected at hc
      push Not at hc
      obtain ⟨P,hp,v,w,hw⟩ := hc
      let Q := fun e => P (G.a e)
      have he (x e) (hi : incident G.a G.b x e) : P x ↔ Q e := by
        rcases hi with rfl|rfl
        · rfl
        · exact (hp e (mem_univ e)).symm
      have lt : Fintype.card (Subtype P) < n := by
        obtain ⟨x,hx⟩ : ∃ x, ¬P x := by grind
        exact lt_of_lt_of_le (Fintype.card_subtype_lt hx) (by omega)
      have lt' : Fintype.card {x // ¬P x} < n := by
        obtain ⟨x,hx⟩ : ∃ x, P x := by grind
        exact lt_of_lt_of_le (Fintype.card_subtype_lt (p := fun y => ¬P y) (not_not.mpr hx)) (by omega)
      rw [factor G P Q he U, factor G P Q he W]
      exact congrArg₂ (· * ·) (ih _ _ _ lt) (ih _ _ _ lt')

end Lift

/-- Rigid contractions determine all closed contractions, including disconnected ones. -/
theorem rigid_determines : A := by
  intro S T U h V E _ _ G
  exact Lift.all_cases h (Fintype.card V + 1) V E G (Nat.lt_succ_self _)

#print axioms rigid_determines
end ManyRegion
