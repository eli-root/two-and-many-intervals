import ManyRegion.Whitney
import Mathlib.Order.Partition.Finpartition

namespace ManyRegion.Network
open Finset
open scoped Classical
noncomputable section

variable {E : Type} [Fintype E] {M d : ℕ} [NeZero M]

abbrev Wick (E : Type) [Fintype E] := Finpartition (univ : Finset (E × Bool))
abbrev Block (P : Wick E) := ↥P.parts
def vertex (P : Wick E) (p : E × Bool) : Block P :=
  ⟨P.part p, P.part_mem.mpr (mem_univ _)⟩

theorem all_used (P : Wick E) : Function.Surjective (vertex P) := by
  intro w
  obtain ⟨p,hp⟩ := P.nonempty_of_mem_parts w.property
  exact ⟨p,Subtype.ext (P.part_eq_of_mem w.property hp)⟩

def tailV (P : Wick E) (e : E) := vertex P (e,false)
def headV (P : Wick E) (e : E) := vertex P (e,true)

/-- The graph step applied directly to partitions of the half-edges. -/
theorem partition_recovery (P Q : Wick E) (hg : Three (tailV P) (headV P))
    (ne : ∀ e, tailV P e ≠ headV P e)
    (h : differences (tailV P) (headV P) = differences (tailV Q) (headV Q)) :
    ∃ g : Block P ≃ Block Q, ∀ e,
      (g (tailV P e) = tailV Q e ∧ g (headV P e) = headV Q e) ∨
      (g (tailV P e) = headV Q e ∧ g (headV P e) = tailV Q e) := by
  apply rigid_graph hg ne h
  intro w
  obtain ⟨⟨e,b⟩,rfl⟩ := all_used Q w
  cases b
  · exact ⟨e,.inl rfl⟩
  · exact ⟨e,.inr rfl⟩

/-- A cumulant array on each block, at the fixed test positions.
Each half-edge gets a vector component. -/
abbrev ArrayK (E : Type) (d : ℕ) := (B : Finset (E × Bool)) → (↥B → Fin d) → ℝ

def blockProduct (κ : ArrayK E d) (P : Wick E) (j : E × Bool → Fin d) :=
  ∏ b : Block P, κ b.val (fun x => j x.val)

/-- Moment-cumulant formula for independent copies. Mixed-copy cumulants
vanish. No restriction on the number of blocks in the same copy. -/
def moment (κ : ArrayK E d) (j : E × Bool → Fin d) (c : E × Bool → ZMod M) :=
  ∑ P : Wick E, if ∃ u : Block P → ZMod M, ∀ x, u (vertex P x) = c x
    then blockProduct κ P j else 0

def sheet (r s : E → ZMod M) (x : E × Bool) :=
  if x.2 then s x.1 + r x.1 else s x.1

/-- Moment of the product of the O_r probes. The shared component index
implements each dot product, and s ranges over the starting sheets. -/
def probe (κ : ArrayK E d) (r : E → ZMod M) :=
  ∑ s : E → ZMod M, ∑ j : E → Fin d, moment κ (fun x => j x.1) (sheet r s)

def graphWeight (κ : ArrayK E d) (P : Wick E) :=
  ∑ j : E → Fin d, blockProduct κ P (fun x => j x.1)

def fits (P : Wick E) (r : E → ZMod M) (u : Block P → ZMod M) :=
  ∀ e, u (headV P e) - u (tailV P e) = r e

def solutions (P : Wick E) (r : E → ZMod M) :=
  univ.filter (fits P r)

/-- Translation by a solution reduces the assignment count to the number
of labellings constant on each connected component. -/
theorem count (P : Wick E) (r : E → ZMod M) (u : Block P → ZMod M) (h : fits P r u) :
    #(solutions P r) = #(solutions P (0 : E → ZMod M)) := by
  apply card_bij' (fun v _ => v-u) (fun v _ => v+u)
  · intro v hv
    have hv' := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_univ _, fun e => ?_⟩
    simp only [Pi.sub_apply,Pi.zero_apply]
    rw [sub_sub_sub_comm,hv' e,h e,sub_self]
  · intro v hv
    have hv' := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_univ _,fun e => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,hv' e,h e,Pi.zero_apply,zero_add]
  · intro v _; exact sub_add_cancel v u
  · intro v _; exact add_sub_cancel_right v u

private lemma expand_block (P : Wick E) (c : E × Bool → ZMod M) (x : ℝ) :
    (if ∃ u : Block P → ZMod M, ∀ i, u (vertex P i) = c i then x else 0) =
    ∑ u : Block P → ZMod M, if ∀ i, u (vertex P i) = c i then x else 0 := by
  split
  next h =>
    obtain ⟨u,hu⟩ := h
    rw [Fintype.sum_eq_single u,ite_eq_left hu]
    intro v hv
    apply ite_eq_right
    intro e
    apply hv
    funext b
    obtain ⟨i,rfl⟩ := all_used P b
    exact (e i).trans (hu i).symm
  next h =>
    exact (sum_eq_zero (fun u _ => ite_eq_right (fun e => h ⟨u,e⟩))).symm

private lemma sum_starts (P : Wick E) (r : E → ZMod M) (u : Block P → ZMod M) (x : ℝ) :
    (∑ s : E → ZMod M, if ∀ i, u (vertex P i) = sheet r s i then x else 0) =
      if fits P r u then x else 0 := by
  let s := fun e => u (tailV P e)
  rw [Fintype.sum_eq_single s]
  · have eq : (∀ i, u (vertex P i) = sheet r s i) ↔ fits P r u := by
      constructor
      · intro h e
        rw [sub_eq_iff_eq_add']
        exact h (e,true)
      · rintro h ⟨e,b⟩
        cases b
        · rfl
        · exact sub_eq_iff_eq_add'.mp (h e)
    simp only [eq]
  intro t ht
  exact ite_eq_right (fun h => ht (funext fun e => (h (e,false)).symm))

/-- Exact modular expansion. This holds at every M, including when a cycle
sum can wrap around the sheet group. -/
theorem network_sum (κ : ArrayK E d) (r : E → ZMod M) :
    probe κ r = ∑ P : Wick E, (#(solutions P r) : ℝ) * graphWeight κ P := by
  unfold probe moment
  simp_rw [sum_comm (s := (univ : Finset (E → Fin d))) (t := (univ : Finset (Wick E)))]
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  rw [sum_comm,graphWeight,mul_sum]
  apply sum_congr rfl
  intro j _
  simp_rw [expand_block]
  rw [sum_comm]
  simp_rw [sum_starts]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

#print axioms network_sum
#print axioms count
#print axioms partition_recovery

end
end ManyRegion.Network
