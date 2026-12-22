module

public import OnlineTransportation.ResidualCycle
public import OnlineTransportation.ResidualBellman

/-!
# Exact work increments from Bellman–Ford

`shortest` proves convergence and returns a simple path. For the converse to path lifting,
`dual` sums the residual inequalities over any new matching. Old column prices cancel
even when sites repeat. `residual` identifies the work increment at every free label and
certifies that the computed rotation is optimal for use in the next step.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Residual
open Function Finset

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] {c : Supply m}
  {v : Fin m → X} {x : Fin n → X} {M : Fin n → Slot c} {y : X}

/-- At most m−1 displacement arcs suffice. Minimum-hop ties remove even zero cycles. -/
theorem shortest (hM : Injective M) (ho : cost v x M = W v x (used M))
    (y : X) (w : Fin m) :
    let z := bellman v x M y (m - 1) w
    Simple M z.rows w ∧ z.val = route v x M y z.rows w ∧
      ∀ L, z.val ≤ route v x M y L w := by
  let z := bellman v x M y (m - 1) w
  obtain ⟨_, he, hl, hs⟩ := bounded v x M y (m - 1) w
  have h (L : List (Fin n)) :
      ∃ P, Simple M P w ∧ route v x M y P w ≤ route v x M y L w ∧
        (P = L ∨ P.length < L.length) := by
    obtain ⟨P, hp, ht, hw, hd⟩ := shorten hM ho L w
    refine ⟨P, hp, ?_, hd⟩
    unfold route
    rw [ht]
    exact add_le_add_right hw _
  refine ⟨?_, he, ?_⟩
  · obtain ⟨P, hp, hc, ht | ht⟩ := h z.rows
    · exact ht ▸ hp
    exact ((hs P ht).not_ge (hc.trans_eq he.symm)).elim
  intro L
  obtain ⟨P, hp, hc, _⟩ := h L
  exact (hl P hp.length).trans hc

/-- The computed prices satisfy every signed displacement constraint. -/
theorem prices (hM : Injective M) (ho : cost v x M = W v x (used M)) (y : X) :
    let q := fun w ↦ (bellman v x M y (m - 1) w).val
    (∀ w, q w ≤ dist y (v w)) ∧ ∀ r w, q w ≤ q (src M r) + delta v x M r w := by
  constructor
  · intro w
    simpa [route, start, walk] using (shortest hM ho y w).2.2 []
  intro r w
  have h := (shortest hM ho y w).2.2 (r :: (bellman v x M y (m - 1) (src M r)).rows)
  rw [route_cons, ← (shortest hM ho y (src M r)).2.1] at h
  exact h

/-- Every exact-image assignment costs at least the old cost plus the price
of the added column. Each old row pays a price difference. -/
theorem dual (hM : Injective M) {q : Fin m → ℝ}
    (h₀ : ∀ w, q w ≤ dist y (v w))
    (h₁ : ∀ r w, q w ≤ q (src M r) + delta v x M r w)
    {i : Slot c} (hi : i ∉ used M)
    {N : Fin (n + 1) → Slot c} (hN : Injective N) (hu : used N = insert i (used M)) :
    cost v x M + q i.1 ≤ cost v (push y x) N := by
  have he := congrArg (fun A : Finset (Slot c) ↦ ∑ k ∈ A, q k.1) hu
  rw [sum_insert hi, used, sum_image hN.injOn, used, sum_image hM.injOn,
    Fin.sum_univ_succ] at he
  have h : (∑ r : Fin n, q (N r.succ).1) ≤
      ∑ r : Fin n, (q (M r).1 + (dist (x r) (v (N r.succ).1) - dist (x r) (v (M r).1))) :=
    sum_le_sum fun r _ ↦ h₁ r (N r.succ).1
  rw [sum_add_distrib, sum_sub_distrib] at h
  unfold cost
  rw [Fin.sum_univ_succ]
  simp only [push, Fin.cons_zero, Fin.cons_succ]
  linarith only [h, he, h₀ (N 0).1]

/-- Exact value and a next optimal auxiliary matching, for every free slot. -/
theorem residual (hM : Injective M) (ho : cost v x M = W v x (used M))
    (y : X) (i : Slot c) (hi : i ∉ used M) :
    let z := bellman v x M y (m - 1) i.1
    z.val = W v (push y x) (insert i (used M)) - W v x (used M) ∧
    Injective (lift M z.rows i) ∧ used (lift M z.rows i) = insert i (used M) ∧
    cost v (push y x) (lift M z.rows i) = W v (push y x) (insert i (used M)) := by
  obtain ⟨hs, he, _⟩ := shortest hM ho y i.1
  obtain ⟨hl, hu, hc⟩ := lift_path (v := v) (x := x) hM hs.rows hi y
  rw [← he] at hc
  obtain ⟨N, hN, hn, cn⟩ := attain_W v (push y x) hl
  rw [hu] at hn cn
  obtain ⟨h₀, h₁⟩ := prices hM ho y
  have low := dual hM h₀ h₁ hi hN hn
  have high := W_le (v := v) (x := push y x) hl
  rw [hu] at high
  have eq := high.antisymm (hc.le.trans (low.trans_eq cn))
  exact ⟨by rw [eq, hc, ho, add_sub_cancel_left], hl, hu, eq.symm⟩

end OnlineTransportation.WFA.Residual
