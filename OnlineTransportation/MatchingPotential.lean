module

public import OnlineTransportation.MatchingExchange

/-!
# A potential for each comparison site

`monotone_V` allows the proof to spend one site's increment per step. In `exchange`
the alternative endpoint can depend on that site, while the online choice is fixed.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA
open Function Finset

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] {c : Supply m}
  {v : Fin m → X} {x : Fin n → X} {a : Fin n → Slot c} {γ : ℝ}

/-- A column shift and a row shift of the scaled distance matrix. -/
def b (γ : ℝ) (v : Fin m → X) (j : Fin m) (y : X) (k : Slot c) : ℝ :=
  γ * dist y (v k.1) + dist (v j) (v k.1) - dist (v j) y

/-- Total shifted cost on an assignment. -/
def shifted (γ : ℝ) (v : Fin m → X) (x : Fin n → X) (j : Fin m) (a : Fin n → Slot c) :=
  ∑ r, b γ v j (x r) (a r)

/-- The potential may optimize over all images, including labels already used online. -/
def V (c : Supply m) (γ : ℝ) (v : Fin m → X) (x : Fin n → X) (j : Fin m) : ℝ :=
  sInf (shifted γ v x j '' {a : Fin n → Slot c | Injective a})

theorem b_bounds (hg : 1 ≤ γ) (j : Fin m) (y : X) (k : Slot c) :
    0 ≤ b γ v j y k ∧ b γ v j y k ≤ (γ + 1) * dist y (v k.1) := by
  unfold b
  have h := dist_triangle (v j) (v k.1) y
  rw [dist_comm (v k.1)] at h
  constructor
  · linarith [mul_le_mul_of_nonneg_right hg (dist_nonneg (x := y) (y := v k.1))]
  · linarith [dist_triangle (v j) y (v k.1)]

theorem b_home (y : X) (k : Slot c) :
    b γ v k.1 y k = (γ - 1) * dist y (v k.1) := by
  rw [b, dist_self, dist_comm (v k.1)]
  ring

theorem shifted_push (j : Fin m) (y : X) (i : Slot c) :
    shifted γ v (push y x) j (push i a) = b γ v j y i + shifted γ v x j a := by
  simp [shifted, push, Fin.sum_univ_succ]

theorem attain_V (hn : n ≤ c.total) (γ : ℝ) (v : Fin m → X) (x : Fin n → X) (j : Fin m) :
    ∃ a : Fin n → Slot c, Injective a ∧ shifted γ v x j a = V c γ v x j := by
  obtain ⟨a, ha, he, _⟩ := attain (shifted γ v x j)
    (s := {b : Fin n → Slot c | Injective b}) (feasible hn)
  exact ⟨a, ha, he⟩

theorem V_le (ha : Injective a) (γ : ℝ) (v : Fin m → X) (x : Fin n → X) (j : Fin m) :
    V c γ v x j ≤ shifted γ v x j a := by
  obtain ⟨M, _, he, hl⟩ := attain (shifted γ v x j)
    (s := {b : Fin n → Slot c | Injective b}) ⟨a, ha⟩
  exact he.ge.trans (hl a ha)

/-- Delete the newest edge from an optimizer. Its remaining image is unrestricted. -/
theorem monotone_V (hg : 1 ≤ γ) (hn : n < c.total) (v : Fin m → X)
    (x : Fin n → X) (y : X) (j : Fin m) :
    V c γ v x j ≤ V c γ v (push y x) j := by
  obtain ⟨N, hN, he⟩ := attain_V hn γ v (push y x) j
  obtain ⟨z, a, rfl⟩ := Fin.exists_cons N
  rw [← he, shifted_push]
  exact (V_le (inj_push.mp hN).2 γ v x j).trans (le_add_of_nonneg_left (b_bounds hg j y z).1)

/-- The shifts depend only on the row and column sets. -/
theorem shifted_eq (ha : Injective a) (γ : ℝ) (v : Fin m → X) (x : Fin n → X) (j : Fin m) :
    shifted γ v x j a = γ * cost v x a + (∑ k ∈ used a, dist (v j) (v k.1)) -
      ∑ r, dist (v j) (x r) := by
  rw [cost, used, sum_image ha.injOn, mul_sum]
  simp only [shifted, b, sum_sub_distrib, sum_add_distrib]

/-- A single comparison step, valid even for an unreachable old online image. -/
theorem exchange (hg : 1 ≤ γ) (ha : Injective a) (y : X) (i : Slot c)
    (hi : Best γ v x (used a) y i) (j : Fin m) :
    dist y (v i.1) + γ * (W v (push y x) (insert i (used a)) - W v x (used a)) ≤
      2 * dist y (v j) + V c γ v (push y x) j - V c γ v x j := by
  obtain ⟨M, hM, hm, cm⟩ := attain_W v x ha
  have hn := room (inj_push.mpr ⟨hi.1, ha⟩)
  obtain ⟨N, hN, cn⟩ := attain_V hn γ v (push y x) j
  obtain ⟨z, B, rfl⟩ := Fin.exists_cons N
  obtain ⟨hz, hb⟩ := inj_push.mp hN
  obtain ⟨k, P, Q, hk, hp, hu, hq, hs⟩ := switch hM hz hb (fun r ↦ b γ v j (x r))
  rw [hm] at hk hu
  have bal : shifted γ v (push y x) j (push z P) + shifted γ v x j Q =
      shifted γ v x j M + V c γ v (push y x) j := by
    rw [← cn, shifted_push, shifted_push]
    unfold shifted
    linarith only [hs]
  rw [shifted_eq hp, shifted_eq hM, hu, hm, sum_insert hk, Fin.sum_univ_succ, cm] at bal
  simp only [push, Fin.cons_zero, Fin.cons_succ] at bal
  have hw := W_le (v := v) (x := push y x) hp
  rw [hu] at hw
  have hmin := hi.2 k hk
  unfold score at hmin
  rw [dist_comm (v j) y] at bal
  linarith only [bal, V_le hq γ v x j, mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ γ),
    hmin, dist_triangle y (v j) (v k.1)]

end OnlineTransportation.WFA
