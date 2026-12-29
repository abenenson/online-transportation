module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The sharp deterministic factor for online transportation

Fix a positive integer capacity at each of m labelled sites. A policy must
serve every feasible prefix without knowing the stopping time. The least
factor uniform over all geometries is 2m − 1, with no additive allowance.

The single proof placeholder is intentional. The library proves the theorem
in `OnlineTransportation.SharpFactor`, which `Solution` imports for comparison.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation

variable {m : ℕ}

/-- A positive supply at each site, fixed before the first arrival. -/
structure Supply (m : ℕ) where
  cap : Fin m → ℕ
  pos : ∀ i, 0 < cap i

/-- Total number of slots. -/
def Supply.total (c : Supply m) : ℕ := ∑ i, c.cap i

end OnlineTransportation

namespace OnlineTransportation.WFA
open Finset Function

variable {m n : ℕ} {X : Type*} {c : Supply m}

/-- Each copy has a separate label, even at a site of very large capacity. -/
abbrev Slot (c : Supply m) := Σ j, Fin (c.cap j)

/-- Add the newest entry at index zero. -/
abbrev push {α : Type*} (y : α) (x : Fin n → α) : Fin (n + 1) → α := Fin.cons y x

/-- A deterministic function of the history, past actions and current arrival. -/
abbrev Policy (X : Type*) (c : Supply m) :=
  ∀ n : ℕ, (Fin n → X) → (Fin n → Slot c) → X → Slot c

/-- Earlier decisions are preserved on every extension. -/
def run (p : Policy X c) : {n : ℕ} → (Fin n → X) → Fin n → Slot c
  | 0, _ => Fin.elim0
  | n + 1, x =>
    let a := run p (Fin.tail x)
    push (p n (Fin.tail x) a (x 0)) a

/-- No slot reuse at any admissible stopping time. -/
def Legal (p : Policy X c) : Prop :=
  ∀ {n : ℕ} (x : Fin n → X), n ≤ c.total → Injective (run p x)

variable [PseudoMetricSpace X]

/-- Ordinary matching cost. -/
def cost (v : Fin m → X) (x : Fin n → X) (a : Fin n → Slot c) : ℝ :=
  ∑ r, dist (x r) (v (a r).1)

/-- One policy per geometry must work across all lengths, inputs and comparators. -/
def factors {m : ℕ} (c : Supply m) : Set ℝ :=
  {R | ∀ (X : Type) [PseudoMetricSpace X] (v : Fin m → X),
    ∃ p : Policy X c, Legal p ∧ ∀ (n : ℕ) (x : Fin n → X), n ≤ c.total →
      ∀ a : Fin n → Slot c, Injective a → cost v x (run p x) ≤ R * cost v x a}

/-- Matching attains the minimum. The converse allows every legal policy. -/
theorem sharp_factor {m : ℕ} [NeZero m] (c : Supply m) :
    IsLeast (factors c) (2 * m - 1) := by
  sorry

end OnlineTransportation.WFA
