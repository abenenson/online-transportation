module

public import OnlineTransportation.MatchingBound

/-!
# Counting zero-distance classes in a comparison support

`location_eq` identifies coincident labels. `class_bound` charges their potential once.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Classes
open Function Finset

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] {c : Supply m}
  {v : Fin m → X} {x : Fin n → X} {a : Fin n → Slot c} {γ : ℝ} {p : Policy X c}

/-- Canonical index of a class under a reflexive relation. -/
def rep (R : Fin m → Fin m → Prop) (hr : ∀ i, R i i) (i : Fin m) : Fin m :=
  Classical.choose (show ∃ j, R i j from ⟨i,hr i⟩)

theorem related {R : Fin m → Fin m → Prop} (hr : ∀ i, R i i) (i : Fin m) :
    R i (rep R hr i) :=
  Classical.choose_spec (show ∃ j, R i j from ⟨i,hr i⟩)

theorem same {R : Fin m → Fin m → Prop} (hr : ∀ i, R i i) {i j : Fin m}
    (e : ∀ k, R i k ↔ R j k) : rep R hr i = rep R hr j := by
  have h : R i = R j := funext fun k ↦ propext (e k)
  unfold rep
  exact (show ∀ (f g : Fin m → Prop) (u : ∃ k, f k) (w : ∃ k, g k),
    f = g → Classical.choose u = Classical.choose w by rintro f _ _ _ rfl; rfl)
      _ _ _ _ h

/-- A representative label for each pseudometric location. -/
def location (v : Fin m → X) := rep (fun i j ↦ dist (v i) (v j) = 0) (fun _ ↦ dist_self _)

private theorem zero (i : Fin m) : dist (v i) (v (location v i)) = 0 :=
  related (R := fun i j ↦ dist (v i) (v j) = 0) _ _

theorem location_eq (i j : Fin m) : location v i = location v j ↔ dist (v i) (v j) = 0 := by
  constructor
  · intro e
    have h := zero (v := v) i
    rw [e] at h
    exact le_antisymm ((dist_triangle _ (v (location v j)) _).trans
      (by rw [h,dist_comm _ (v j),zero,add_zero])) dist_nonneg
  intro h
  apply same
  intro k
  have a := dist_triangle (v i) (v j) (v k)
  have b := dist_triangle (v j) (v i) (v k)
  rw [dist_comm (v j) (v i)] at b
  constructor <;> intro e <;> linarith [dist_nonneg (x := v i) (y := v k),
    dist_nonneg (x := v j) (y := v k)]

private theorem near (y : X) (i : Fin m) : dist y (v (location v i)) = dist y (v i) := by
  have h := dist_triangle y (v i) (v (location v i))
  have e := dist_triangle y (v (location v i)) (v i)
  rw [dist_comm (v (location v i)) (v i)] at e
  linarith [zero (v := v) i]

private theorem local_edge (y : X) (k : Slot c) :
    b γ v (location v k.1) y k = (γ - 1) * dist y (v k.1) := by
  rw [b,dist_comm (v (location v k.1)),zero,dist_comm _ y,near]
  ring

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
private theorem telescope (hg : 1 ≤ γ) (hp : Minimizes γ v p) (ha : Injective a)
    (J : Finset (Fin m)) (hs : ∀ r, location v (a r).1 ∈ J) :
    cost v x (run p x) + γ * W v x (used (run p x)) ≤
      2 * cost v x a + ∑ j ∈ J, V c γ v x j := by
  induction x using Fin.consInduction with
  | elim0 => simp [empty_cost, empty_work, empty_V]
  | @cons n y x ih =>
    obtain ⟨k, A, rfl⟩ := Fin.exists_cons a
    obtain ⟨_, hA⟩ := inj_push.mp ha
    have hn : n < c.total := room ha
    have h := ih hA (fun r ↦ by simpa using hs r.succ)
    have e := exchange hg (hp.legal x hn.le) y _ (hp x hn y) (location v k.1)
    rw [near] at e
    have d := single_le_sum (s := J)
      (f := fun j ↦ V c γ v (push y x) j - V c γ v x j)
      (fun j _ ↦ sub_nonneg.mpr (monotone_V hg hn v x y j))
      (a := location v k.1) (by simpa using hs 0)
    rw [sum_sub_distrib] at d
    change cost v (push y x) (run p (push y x)) + γ * W v (push y x)
      (used (run p (push y x))) ≤ 2 * cost v (push y x) (push k A) + _
    rw [run_push, cost_push, used_push, cost_push]
    linarith only [h, e, d]

private theorem edge_sum (hg : 1 ≤ γ) (y : X) (k : Slot c)
    {J : Finset (Fin m)} (hk : location v k.1 ∈ J) :
    (∑ j ∈ J, b γ v j y k) ≤ ((J.card : ℝ) * (γ + 1) - 2) * dist y (v k.1) := by
  have h : (∑ j ∈ J.erase (location v k.1), b γ v j y k) ≤
      ∑ _j ∈ J.erase (location v k.1), (γ + 1) * dist y (v k.1) :=
    sum_le_sum fun j _ ↦ (b_bounds hg j y k).2
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hk, Nat.cast_sub (card_pos.mpr ⟨_, hk⟩),
    Nat.cast_one] at h
  rw [← sum_erase_add _ _ hk, local_edge]
  linarith

/-- Each comparator edge pays two units less at its own site. -/
private theorem terminal (hg : 1 ≤ γ) (ha : Injective a) :
    (∑ j ∈ (support a).image (location v), V c γ v x j) ≤
      (((support a).image (location v)).card * (γ + 1) - 2) * cost v x a := by
  refine (sum_le_sum fun j _ ↦ V_le ha γ v x j).trans ?_
  unfold shifted cost
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun r _ ↦ edge_sum hg _ _
    (mem_image_of_mem _ (mem_image_of_mem _ (mem_used.mpr ⟨r, rfl⟩)))

/-- Count one potential per zero-distance class of each optimum. -/
theorem class_bound (hg : 1 ≤ γ) (hp : Minimizes γ v p) (hn : n ≤ c.total)
    (ha : Optimal v x a) :
    cost v x (run p x) ≤
      (1 + (((support a).image (location v)).card - 1 : ℝ) * (γ + 1)) * cost v x a := by
  obtain ⟨M, hM, _, he⟩ := attain_W v x (hp.legal x hn)
  have low := ha.2 M hM
  rw [he] at low
  have h := telescope hg hp (x := x) ha.1 ((support a).image (location v))
    (fun r ↦ mem_image_of_mem _ (mem_image_of_mem _ (mem_used.mpr ⟨r, rfl⟩)))
  linarith only [h, terminal (v := v) (x := x) hg ha.1,
    mul_le_mul_of_nonneg_left low (show 0 ≤ γ by linarith)]

end OnlineTransportation.WFA.Classes
