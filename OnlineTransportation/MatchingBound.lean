module

public import OnlineTransportation.MatchingPotential

/-!
# Sharp strict bounds for matching work functions

`scaled` compares to each optimal support. `support_bound` specializes it to weight one.
`settlement` fixes a policy before all requests and compares to every feasible assignment.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA
open Function Finset

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] {c : Supply m}
  {v : Fin m → X} {x : Fin n → X} {a : Fin n → Slot c} {γ : ℝ} {p : Policy X c}

theorem empty_cost (v : Fin m → X) (x : Fin 0 → X) (a : Fin 0 → Slot c) :
    cost v x a = 0 := by simp [cost]

private theorem empty_work (v : Fin m → X) (x : Fin 0 → X) (a : Fin 0 → Slot c) :
    W v x (used a) = 0 := by
  obtain ⟨M, _, _, he⟩ := attain_W v x (injective_of_subsingleton a)
  exact he.symm.trans (empty_cost _ _ M)

private theorem empty_V (c : Supply m) (γ : ℝ) (v : Fin m → X) (x : Fin 0 → X) (j : Fin m) :
    V c γ v x j = 0 := by
  obtain ⟨M, _, he⟩ := attain_V (Nat.zero_le c.total) γ v x j
  rw [← he]
  simp [shifted]

/-- Fix the comparison support only for the analysis. Sum all its nonnegative
increments, spending one of them against the current comparison edge. -/
theorem telescope (hg : 1 ≤ γ) (hp : Minimizes γ v p) (ha : Injective a)
    (J : Finset (Fin m)) (hs : ∀ r, (a r).1 ∈ J) :
    cost v x (run p x) + γ * W v x (used (run p x)) ≤
      2 * cost v x a + ∑ j ∈ J, V c γ v x j := by
  induction x using Fin.consInduction with
  | elim0 => simp [empty_cost, empty_work, empty_V]
  | @cons n y x ih =>
    obtain ⟨k, A, rfl⟩ := Fin.exists_cons a
    obtain ⟨_, hA⟩ := inj_push.mp ha
    have hn : n < c.total := room ha
    have h := ih hA (fun r ↦ by simpa using hs r.succ)
    have e := exchange hg (hp.legal x hn.le) y _ (hp x hn y) k.1
    have d := single_le_sum (s := J)
      (f := fun j ↦ V c γ v (push y x) j - V c γ v x j)
      (fun j _ ↦ sub_nonneg.mpr (monotone_V hg hn v x y j)) (a := k.1) (by simpa using hs 0)
    rw [sum_sub_distrib] at d
    change cost v (push y x) (run p (push y x)) + γ * W v (push y x)
      (used (run p (push y x))) ≤ 2 * cost v (push y x) (push k A) + _
    rw [run_push, cost_push, used_push, cost_push]
    linarith only [h, e, d]

private theorem edge_sum (hg : 1 ≤ γ) (y : X) (k : Slot c)
    {J : Finset (Fin m)} (hk : k.1 ∈ J) :
    (∑ j ∈ J, b γ v j y k) ≤ ((J.card : ℝ) * (γ + 1) - 2) * dist y (v k.1) := by
  have h : (∑ j ∈ J.erase k.1, b γ v j y k) ≤
      ∑ _j ∈ J.erase k.1, (γ + 1) * dist y (v k.1) :=
    sum_le_sum fun j _ ↦ (b_bounds hg j y k).2
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hk, Nat.cast_sub (card_pos.mpr ⟨_, hk⟩),
    Nat.cast_one] at h
  rw [← sum_erase_add _ _ hk, b_home]
  linarith

/-- Each comparator edge pays two units less at its own site. -/
theorem terminal (hg : 1 ≤ γ) (ha : Injective a) :
    (∑ j ∈ support a, V c γ v x j) ≤
      ((support a).card * (γ + 1) - 2) * cost v x a := by
  refine (sum_le_sum fun j _ ↦ V_le ha γ v x j).trans ?_
  unfold shifted cost
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun r _ ↦ edge_sum hg _ _
    (mem_image_of_mem _ (mem_used.mpr ⟨r, rfl⟩))

/-- Every minimizing tie choice, every optimum and every stopping time. -/
theorem scaled (hg : 1 ≤ γ) (hp : Minimizes γ v p) (hn : n ≤ c.total)
    (ha : Optimal v x a) :
    cost v x (run p x) ≤ (1 + ((support a).card - 1 : ℝ) * (γ + 1)) * cost v x a := by
  obtain ⟨M, hM, _, he⟩ := attain_W v x (hp.legal x hn)
  have low := ha.2 M hM
  rw [he] at low
  have h := telescope hg hp (x := x) ha.1 (support a)
    (fun r ↦ mem_image_of_mem _ (mem_used.mpr ⟨r, rfl⟩))
  linarith only [h, terminal (v := v) (x := x) hg ha.1,
    mul_le_mul_of_nonneg_left low (show 0 ≤ γ by linarith)]

/-- The coefficient is minimized at one for every positive support size. -/
theorem coefficient_min (s : ℕ) (hs : 1 ≤ s) (hg : 1 ≤ γ) :
    2 * (s : ℝ) - 1 ≤ 1 + (s - 1 : ℝ) * (γ + 1) := by
  have h : (1 : ℝ) ≤ s := by exact_mod_cast hs
  linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hg)]

/-- For singleton support the entire family gives coefficient one. -/
theorem coefficient (s : ℕ) (hs : 1 ≤ s) (hg : 1 ≤ γ) :
    1 + (s - 1 : ℝ) * (γ + 1) = 2 * s - 1 ↔ s = 1 ∨ γ = 1 := by
  constructor
  · intro he
    have h : ((s : ℝ) - 1) * (γ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h with e | e
    · left
      exact_mod_cast sub_eq_zero.mp e
    · exact Or.inr (sub_eq_zero.mp e)
  · intro h
    apply le_antisymm _ (coefficient_min s hs hg)
    rcases h with rfl | rfl
    · norm_num
    · linarith

/-- Ordinary WFA compared with any optimal support, including ties of different sizes. -/
theorem support_bound (hp : Minimizes 1 v p) (hn : n ≤ c.total) (ha : Optimal v x a) :
    cost v x (run p x) ≤ (2 * (support a).card - 1 : ℝ) * cost v x a := by
  linarith only [scaled le_rfl hp hn ha]

/-- No division by the offline cost is required. -/
theorem zero_cost (hp : Minimizes 1 v p) (hn : n ≤ c.total) (ha : Optimal v x a)
    (hz : cost v x a = 0 ∨ n = 0) : cost v x (run p x) = 0 := by
  rcases hz with hz | rfl
  · apply le_antisymm _ cost_nonneg
    simpa [hz] using support_bound hp hn ha
  exact empty_cost _ _ _

/-- The uniform guarantee does not require an optimal comparator. -/
theorem uniform_bound [NeZero m] (hp : Minimizes 1 v p) (hn : n ≤ c.total) (ha : Injective a) :
    cost v x (run p x) ≤ (2 * m - 1 : ℝ) * cost v x a := by
  obtain ⟨o, ho⟩ := exists_optimal v c x hn
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hs : ((support o).card : ℝ) ≤ m := by exact_mod_cast card_finset_fin_le (support o)
  exact (support_bound hp hn ho).trans
    ((mul_le_mul_of_nonneg_right (by linarith) cost_nonneg).trans
      (mul_le_mul_of_nonneg_left (ho.2 a ha) (by linarith)))

/-- The deterministic transportation bound with arbitrary positive capacities. -/
theorem settlement [NeZero m] (v : Fin m → X) (c : Supply m) :
    ∃ p : Policy X c, Legal p ∧ Minimizes 1 v p ∧ ∀ (n : ℕ) (x : Fin n → X), n ≤ c.total →
      ∀ a : Fin n → Slot c, Injective a →
        cost v x (run p x) ≤ (2 * m - 1 : ℝ) * cost v x a := by
  obtain ⟨p, hl, hp⟩ := exists_minimizing v c 1
  exact ⟨p, hl, hp, fun _ _ hn _ ha ↦ uniform_bound hp hn ha⟩

end OnlineTransportation.WFA
