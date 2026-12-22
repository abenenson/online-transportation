module

public import OnlineTransportation.MatchingStar
public import OnlineTransportation.MatchingBound

/-!
# Least uniform factor at fixed supply

`sharp_factor` combines the policy and converse in a single least-element statement.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA
open Function Finset

/-- One policy per geometry must work across all lengths, inputs and comparators. -/
def factors {m : ℕ} (c : Supply m) : Set ℝ :=
  {R | ∀ (X : Type) [PseudoMetricSpace X] (v : Fin m → X),
    ∃ p : Policy X c, Legal p ∧ ∀ (n : ℕ) (x : Fin n → X), n ≤ c.total →
      ∀ a : Fin n → Slot c, Injective a → cost v x (run p x) ≤ R * cost v x a}

/-- Matching attains the minimum. The converse allows every legal policy. -/
theorem sharp_factor {m : ℕ} [NeZero m] (c : Supply m) :
    IsLeast (factors c) (2 * m - 1) := by
  constructor
  · intro X inst v
    obtain ⟨p,h,_,u⟩ := settlement v c
    exact ⟨p,h,u⟩
  intro R hR
  by_contra! lt
  obtain ⟨p,h,u⟩ := hR (StarPoint m) StarPoint.leaf
  obtain ⟨n,x,a,hn,ha,e⟩ := defeats h lt
  exact e.not_ge (u n x hn a ha.1)

end OnlineTransportation.WFA
