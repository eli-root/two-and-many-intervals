import ManyRegion.Cycle
import ManyRegion.Trace

namespace ManyRegion.Lift
open Finset Matrix
open scoped Classical
noncomputable section
variable {S : Signature} {V E : Type} (G : Diagram S V E) (T : Finset E)

def incoming (v : V) (e : E) := e ∉ T ∧ v = G.b e

/-- The edge with index (i,e) leaves layer i-1 and terminates in that layer
for a tree edge, in layer i for a chord. -/
def cover (m : ℕ) [NeZero m] : Diagram S (Fin m × V) (Fin m × E) where
  tag v := G.tag v.2
  col e := G.col e.2
  a e := (e.1 - 1, G.a e.2)
  b e := (if e.2 ∈ T then e.1 - 1 else e.1, G.b e.2)
  ne e he := G.ne e.2 (congrArg Prod.snd he)
  port v x := (if incoming G T v.2 (G.port v.2 x) then v.1 else v.1 + 1, G.port v.2 x)
  colour v x := G.colour v.2 x
  ends := by
    rintro ⟨i,v⟩ ⟨j,e⟩
    simp only [Prod.mk.injEq, incoming]
    constructor
    · rintro ⟨x,hx,h⟩
      rw [h] at hx
      rcases (G.ends v e).mp ⟨x,h⟩ with h'|h'
      · subst v; left; simp [G.ne e] at hx; subst j; simp
      · subst v
        right
        by_cases he : e ∈ T <;> simp [he] at hx ⊢ <;> subst j <;> simp
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · obtain ⟨x,hx⟩ := (G.ends (G.a e) e).mpr (.inl rfl)
        exact ⟨x,by simp [hx,G.ne e],hx⟩
      · obtain ⟨x,hx⟩ := (G.ends (G.b e) e).mpr (.inr rfl)
        exact ⟨x,by by_cases he : e ∈ T <;> simp [hx,he],hx⟩

variable [Fintype V] [Fintype E]

def transfer (U : Family S) : Matrix (State G) (State G) ℝ :=
  Matrix.of fun i j => ∏ v, localWeight U G v
    (fun e => if incoming G T v e then i e else j e)

theorem transfer_trace (U : Family S) : (transfer G T U).trace = contract U G := by
  simp [trace, contract, transfer]

theorem transfer_power (U : Family S) (n : ℕ) :
    ((transfer G T U)^(n+1)).trace = contract U (cover G T (n+1)) := by
  let : DecidableEq (Fin (n+1) × E) := fun _ _ => Classical.propDecidable _
  let e : (Fin (n+1) → State G) ≃ State (cover G T (n+1)) :=
    { toFun := fun f x => f x.1 x.2
      invFun := fun f i a => f (i,a)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [trace_cycle, contract]
  apply Fintype.sum_equiv e
  intro f
  rw [Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  change (∏ v, localWeight U G v (fun a => if incoming G T v a then f i a else f (i+1) a)) = _
  apply prod_congr rfl
  intro v _
  unfold localWeight
  apply congrArg (U (G.tag v))
  funext x
  apply Fin.ext
  change (if incoming G T v (G.port v x) then f i (G.port v x) else f (i+1) (G.port v x)).val = (f (if incoming G T v (G.port v x) then i else i+1) (G.port v x)).val
  split <;> rfl

theorem cover_rigid [Nonempty V] (r : Ready G.a G.b T) (n : ℕ) :
    Rigid (cover G T (n+4)) := by
  constructor
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact le_trans (by omega : 4 ≤ n+4) (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  intro p q P hp
  have ed (i : Fin (n+4)) (e : E) := hp (i+1,e)
  have main := afterCuts r p q (fun i v => P (i,v)) (by
    intro i e
    simpa only [cover,add_sub_cancel_right] using ed i e)
  rintro ⟨i,v⟩ ⟨j,w⟩
  exact main i v j w

omit [Fintype V] in
theorem degree (v : V) : 3 ≤ #{e | incident G.a G.b v e} := by
  have inj : Function.Injective (G.port v) := by
    intro x y h
    exact Subtype.ext ((G.colour v x).symm.trans ((congrArg G.col h).trans (G.colour v y)))
  have sub : univ.image (G.port v) ⊆ univ.filter (incident G.a G.b v) := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,(G.ends v e).mp (by simpa using he)⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at h
  exact (S.arity _).trans h

theorem prepare (h : Connected G.a G.b univ) :
    ∃ (H : Diagram S V E) (F : Finset E), Ready H.a H.b F ∧
      ∀ U : Family S, contract U H = contract U G := by
  obtain ⟨F,ht,hc⟩ := spanning h
  obtain ⟨c,d,sw,orient'⟩ := orient G.a G.b G.ne F
  have eq (v e) : incident c d v e ↔ incident G.a G.b v e := by
    unfold incident
    rcases sw e with h|h <;> grind
  have ne (e) : c e ≠ d e := by
    have := G.ne e
    rcases sw e with h|h <;> grind
  let H : Diagram S V E := { G with
    a := c
    b := d
    ne := ne
    ends := fun v e => (G.ends v e).trans (eq v e).symm }
  refine ⟨H,F,?_,fun _ => rfl⟩
  change Ready c d F
  refine ⟨?_,ne,?_,?_,?_⟩
  · intro s hs
    have m : inside c d F s = inside G.a G.b F s := by
      ext e
      simp only [inside,mem_filter]
      rcases sw e with h'|h' <;> grind
    rw [m]
    exact ht s hs
  · intro P hp
    apply hc P
    intro e he
    specialize hp e he
    rcases sw e with h'|h' <;> grind
  · intro v
    simp_rw [eq]
    exact degree G v
  · intro v
    simp_rw [eq]
    exact orient' v

theorem connected_case [Nonempty V] (h : Connected G.a G.b univ)
    {U W : Family S} (rigid : RigidEq U W) : contract U G = contract W G := by
  obtain ⟨H,F,r,eq⟩ := prepare G h
  rw [← eq U, ← eq W, ← transfer_trace H F, ← transfer_trace H F]
  apply recover
  intro m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [transfer_power H F U (n+3), transfer_power H F W (n+3)]
  exact rigid _ _ _ (cover_rigid H F r n)
end
end ManyRegion.Lift
