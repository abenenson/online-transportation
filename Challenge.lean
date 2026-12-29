module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The sharp deterministic factor for online transportation

Requests arrive one at a time at points of a metric space. Each must be sent
at once, and for good, to one of m sites with room left. The cost is the total
distance. An online policy is compared with the cheapest assignment of the same
requests to the same sites, with the same capacities. For every m ≥ 1 and every
vector of positive integer capacities, the least deterministic factor that holds
for all metric spaces and all placements of the sites is 2m − 1. The policy may
depend on the space and the placement.

The theorem ranges over pseudometric spaces, which include all metric spaces.
The least factor over metric spaces is the same, because the lower bound comes
from a star, which is a metric space.

The single proof placeholder is intentional. The library proves the theorem
in `OnlineTransportation.SharpFactor`, which `Solution` imports for comparison.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation

variable {m : ℕ}

/-- The capacities of the `m` sites. Site `j` can serve `cap j` requests, at least one. -/
structure Supply (m : ℕ) where
  cap : Fin m → ℕ
  pos : ∀ i, 0 < cap i

/-- The total capacity, which is the largest number of requests that can be served. -/
def Supply.total (c : Supply m) : ℕ := ∑ i, c.cap i

end OnlineTransportation

namespace OnlineTransportation.WFA
open Finset Function

variable {m n : ℕ} {X : Type*} {c : Supply m}

/-- One unit of capacity: a site `j` with a number below `cap j`. All slots of a site
lie at the same point. -/
abbrev Slot (c : Supply m) := Σ j, Fin (c.cap j)

/-- Put the new entry `y` in front of `x`. Sequences are indexed newest first. -/
abbrev push {α : Type*} (y : α) (x : Fin n → α) : Fin (n + 1) → α := Fin.cons y x

/-- A deterministic online policy. It chooses a slot for the new request from the `n`
earlier requests, the slots they received and the new request itself. -/
abbrev Policy (X : Type*) (c : Supply m) :=
  ∀ n : ℕ, (Fin n → X) → (Fin n → Slot c) → X → Slot c

/-- The slots that `p` gives to the requests `x`, served in order of arrival. A new
request never changes an earlier slot. -/
def run (p : Policy X c) : {n : ℕ} → (Fin n → X) → Fin n → Slot c
  | 0, _ => Fin.elim0
  | n + 1, x =>
    let a := run p (Fin.tail x)
    push (p n (Fin.tail x) a (x 0)) a

/-- The policy never uses a slot twice, for any number of requests up to the total capacity. -/
def Legal (p : Policy X c) : Prop :=
  ∀ {n : ℕ} (x : Fin n → X), n ≤ c.total → Injective (run p x)

variable [PseudoMetricSpace X]

/-- The total distance from each request `x r` to the site of its slot `a r`, where
`v j` is the location of site `j`. -/
def cost (v : Fin m → X) (x : Fin n → X) (a : Fin n → Slot c) : ℝ :=
  ∑ r, dist (x r) (v (a r).1)

/-- The factors `R` that can be guaranteed for the capacities `c`. In every space and
for every placement `v` of the sites, some legal policy pays at most `R` times the cost
of any assignment `a` of the same requests to different slots. One policy must do this
for every number of requests up to the total capacity. It may depend on the space, on
`v` and on `c`. There is no additive term. -/
def factors {m : ℕ} (c : Supply m) : Set ℝ :=
  {R | ∀ (X : Type) [PseudoMetricSpace X] (v : Fin m → X),
    ∃ p : Policy X c, Legal p ∧ ∀ (n : ℕ) (x : Fin n → X), n ≤ c.total →
      ∀ a : Fin n → Slot c, Injective a → cost v x (run p x) ≤ R * cost v x a}

/-- For `m ≥ 1` sites and any positive capacities, `2m − 1` is the least uniform
deterministic factor. For every space and placement, some legal policy satisfies the
bound for every number of requests up to the total capacity. Every smaller factor
fails for some space and placement. -/
theorem sharp_factor {m : ℕ} [NeZero m] (c : Supply m) :
    IsLeast (factors c) (2 * m - 1) := by
  sorry

end OnlineTransportation.WFA
