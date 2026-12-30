import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Data.ZMod.Basic

/-! Statements only. Finite real Euclidean spaces are written in orthonormal coordinates.
The symbols A through D below are propositions, not declarations of unproved theorems. -/

noncomputable section
open scoped BigOperators InnerProductSpace Matrix
open Finset

namespace ManyRegion

/-- A colour is used at most once in a tensor. -/
structure Signature where
  X : Type
  Label : Type
  [fx : Fintype X]
  [fl : Fintype Label]
  dim : X → ℕ
  slots : Label → Finset X
  arity : ∀ a, 3 ≤ (slots a).card

attribute [instance] Signature.fx Signature.fl
abbrev Index (S : Signature) (a : S.Label) := (x : ↥(S.slots a)) → Fin (S.dim x)
abbrev Family (S : Signature) := (a : S.Label) → Index S a → ℝ

/-- Each edge has two different ends. At each end exactly one slot uses that edge. -/
structure Diagram (S : Signature) (V E : Type) where
  tag : V → S.Label
  col : E → S.X
  a : E → V
  b : E → V
  ne : ∀ e, a e ≠ b e
  port : (v : V) → ↥(S.slots (tag v)) → E
  colour : ∀ v x, col (port v x) = x.val
  ends : ∀ v e, (∃ x, port v x = e) ↔ v = a e ∨ v = b e

variable {S : Signature} {V E : Type}

abbrev State (G : Diagram S V E) := (e : E) → Fin (S.dim (G.col e))

def localWeight (T : Family S) (G : Diagram S V E) (v : V) (i : State G) : ℝ :=
  T (G.tag v) fun x => Fin.cast (congrArg S.dim (G.colour v x)) (i (G.port v x))

open Classical in
def contract [Fintype V] [Fintype E] (T : Family S) (G : Diagram S V E) : ℝ :=
  ∑ i : State G, ∏ v, localWeight T G v i

/-- Connectivity by the cut criterion, after deleting two possibly equal vertices.
Parallel edges merely repeat a condition. -/
def Rigid [Fintype V] (G : Diagram S V E) : Prop :=
  4 ≤ Fintype.card V ∧ ∀ p q : V, ∀ P : V → Prop,
    (∀ e, G.a e ≠ p → G.a e ≠ q → G.b e ≠ p → G.b e ≠ q →
      (P (G.a e) ↔ P (G.b e))) →
    ∀ v w, v ≠ p → v ≠ q → w ≠ p → w ≠ q → (P v ↔ P w)

def RigidEq (T U : Family S) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Diagram S V E),
    Rigid G → contract T G = contract U G

def ClosedEq (T U : Family S) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Diagram S V E), contract T G = contract U G

/-- A. Agreement on rigid diagrams forces agreement on every closed diagram. -/
def A : Prop := ∀ (S : Signature) (T U : Family S), RigidEq T U → ClosedEq T U

abbrev Rotations (S : Signature) := (x : S.X) → Matrix (Fin (S.dim x)) (Fin (S.dim x)) ℝ

def Orthogonal (g : Rotations S) : Prop := ∀ x, (g x)ᵀ * g x = 1

open Classical in
def rotate (g : Rotations S) (T : Family S) : Family S :=
  fun a i => ∑ j : Index S a, T a j * ∏ x : ↥(S.slots a), g x (i x) (j x)

/-- B. One orthogonal change of coordinates per colour must match all tensors. -/
def B : Prop := ∀ (S : Signature) (T U : Family S), RigidEq T U →
  ∃ g : Rotations S, Orthogonal g ∧ rotate g T = U

namespace Sheets
abbrev Kernel (n : ℕ) := ZMod n → ℝ

def conv {n : ℕ} [NeZero n] (f g : Kernel n) : Kernel n :=
  fun d => ∑ i, f i * g (d - i)

def star {n : ℕ} [NeZero n] (h : ℝ) (f g : Kernel n) : Kernel n :=
  fun d => conv f g d + h * (f 0 * g d + g 0 * f d - f d * g d)

def e {n : ℕ} [NeZero n] (j : ℕ) : Kernel n :=
  fun d => if d = j ∨ d = -(j : ZMod n) then 1 else 0

def f (n h : ℕ) [NeZero n] : Kernel n :=
  fun d => if d = 0 then 0 else (Real.sin (Real.pi * d.val / n) ^ (2*h))⁻¹

def mass (n : ℕ) : ℝ := ((n : ℝ)^2 - 1) / 3

abbrev Product (n : ℕ) (H : Finset ℝ) := (↥H → Kernel n) × ℝ

def Y (n : ℕ) [NeZero n] (H : Finset ℝ) : Product n H :=
  (fun h => f n 1 - (mass n / (1+h.val)) • e 0, -mass n)

def mul {n : ℕ} [NeZero n] {H : Finset ℝ} (u v : Product n H) : Product n H :=
  (fun h => star h.val (u.1 h) (v.1 h), u.2*v.2)

/-- Intersection of all product-closed linear spaces containing the generator.
Evenness is automatic for words. No associativity or unit rule is used. -/
def Generated {n : ℕ} [NeZero n] {H : Finset ℝ} (w : Product n H) : Prop :=
  ∀ J : Submodule ℝ (Product n H), Y n H ∈ J →
    (∀ u ∈ J, ∀ v ∈ J, mul u v ∈ J) → w ∈ J
end Sheets

open Sheets
/-- C. The same distance difference is obtainable simultaneously in all factors. -/
def C : Prop := ∀ (a : ℕ) [NeZero (2*a)], 5 ≤ a → ∀ H : Finset ℝ, (∀ h ∈ H, 0 ≤ h) →
  ∀ j : ℕ, 0 < j → j < a → Generated (n := 2*a) (H := H) (fun _ => e j - 2 • e a, 0)

namespace Charges
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

def weight (q : ℝ) (x : Space d) := q ^ (⟪x, x⟫_ℝ / 2)

def phi (q : ℝ) (L : Submodule ℤ (Space d)) (x : Space d) : ℂ :=
  (∑' l : L, (weight q l.val : ℂ) * Complex.exp (Complex.I * ⟪x, l.val⟫_ℝ)) /
    (↑(∑' l : L, weight q l.val) : ℂ)

def cumulant (q : ℝ) (L : Submodule ℤ (Space d)) (x : Space d) (k : ℕ) : ℝ :=
  iteratedDeriv k (fun t : ℝ => Real.log ((∑' l : L, weight q l.val *
    Real.exp (t * ⟪x, l.val⟫_ℝ)) / (∑' l : L, weight q l.val))) 0

def tilt (q : ℝ) (L K : Submodule ℤ (Space d)) (G : Space d ≃ₗᵢ[ℝ] Space d)
    (Q : QuadraticForm ℝ (Space d)) : Prop :=
  ∀ x, phi q L x = Complex.exp (↑(-Q x / 2) : ℂ) * phi q K (G x)
end Charges

open Charges
/-- D. A Gaussian tilt must vanish and the lattices coincide under G.
Equality of all higher directional cumulants first implies such a tilt. -/
def D : Prop := ∀ (d : ℕ) (L K : Submodule ℤ (Space d))
  [DiscreteTopology L] [DiscreteTopology K] [IsZLattice ℝ L] [IsZLattice ℝ K]
  (q : ℝ), 0 < q → q < 1 → ∀ G : Space d ≃ₗᵢ[ℝ] Space d,
  (∀ Q, tilt q L K G Q → Q = 0 ∧ G '' (L : Set (Space d)) = (K : Set (Space d))) ∧
  ((∀ x k, 3 ≤ k → cumulant q L x k = cumulant q K (G x) k) → ∃ Q, tilt q L K G Q)

end ManyRegion
