module

public import OnlineTransportation.Matching

/-!
# A sharp lower bound for each fixed supply

`lower` uses the classical unit star chase after home requests. A policy that pays
during the preload already loses strictly on a prefix of offline cost zero.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA
open Function Finset

/-- The hub has no capacity. Each labelled leaf is a site. -/
inductive StarPoint (m : ℕ)
  | hub
  | leaf (i : Fin m)
  deriving DecidableEq

variable {m n : ℕ} {c : Supply m} {p : Policy (StarPoint m) c}

namespace StarPoint

/-- Distance to the hub. -/
def arm : StarPoint m → ℝ
  | hub => 0
  | leaf _ => 1

theorem pos (x : StarPoint m) : 0 ≤ arm x := by cases x <;> simp [arm]

instance : MetricSpace (StarPoint m) where
  dist x y := if x = y then 0 else arm x + arm y
  dist_self x := by simp
  dist_comm x y := by simp [eq_comm, add_comm]
  dist_triangle x y z := by
    by_cases h : x = y
    · simp [h]
    by_cases g : y = z
    · simp [g]
    rw [ite_eq_right h, ite_eq_right g]
    split <;> linarith [pos x, pos y, pos z]
  eq_of_dist_eq_zero := by
    intro x y
    split
    · exact fun _ ↦ ‹x = y›
    · cases x <;> cases y <;> simp_all [arm]
      norm_num

theorem center (i : Fin m) : dist hub (leaf i) = 1 := by
  change (if hub = leaf i then 0 else arm hub + arm (leaf i)) = _
  simp [arm]

theorem apart {i j : Fin m} (h : i ≠ j) : dist (leaf i) (leaf j) = 2 := by
  change (if leaf i = leaf j then 0 else arm (leaf i) + arm (leaf j)) = _
  norm_num [arm, h]

end StarPoint

open StarPoint

private theorem next_free (hp : Legal p) (x : Fin n → StarPoint m) (hn : n < c.total)
    (y : StarPoint m) : p n x (run p x) y ∉ used (run p x) := by
  have h := hp (push y x) hn
  rw [run_push] at h
  exact (inj_push.mp h).1

private def HomeFree (A : Finset (Slot c)) : Prop :=
  ∀ j : Fin m, ∃ i ∉ A, i.1 = j

private def Distinct (A : Finset (Slot c)) : Prop :=
  ∀ i ∉ A, ∀ k ∉ A, i.1 = k.1 → i = k

private theorem distinct_iff (A : Finset (Slot c)) :
    Distinct A ↔ (Aᶜ.image Sigma.fst).card = Aᶜ.card := by
  rw [card_image_iff]
  simp [Distinct, Set.InjOn]

private theorem preload (hp : Legal p)
    (hz : ∀ {n : ℕ} (x : Fin n → StarPoint m) (a : Fin n → Slot c),
      Injective a → cost leaf x a = 0 → cost leaf x (run p x) = 0)
    (hn : n + m ≤ c.total) :
    ∃ x : Fin n → StarPoint m, cost leaf x (run p x) = 0 ∧ HomeFree (used (run p x)) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, by simp [cost], fun j ↦ ⟨⟨j, 0, c.pos j⟩, ?_, rfl⟩⟩
    simp [used]
  | succ n ih =>
    obtain ⟨x, hx, hf⟩ := ih (by omega)
    let A := used (run p x)
    have hrun := hp x (by omega)
    have hnot : ¬ Distinct A := by
      rw [distinct_iff, card_compl, card_slot, used_card hrun]
      have := card_finset_fin_le (Aᶜ.image Sigma.fst)
      omega
    unfold Distinct at hnot
    push Not at hnot
    obtain ⟨i, hi, k, hk, he, hne⟩ := hnot
    let y := leaf i.1
    let u := p n x (run p x) y
    have hc := hz (push y x) (push i (run p x)) (inj_push.mpr ⟨hi, hrun⟩)
      (by rw [cost_push, hx, dist_self, add_zero])
    refine ⟨push y x, hc, ?_⟩
    rw [run_push, cost_push, hx, add_zero] at hc
    have hu : i.1 = u.1 := leaf.inj (dist_eq_zero.mp hc)
    rw [run_push, used_push]
    intro j
    by_cases e : j = i.1
    · by_cases ei : i = u
      · have g : k ≠ u := fun h ↦ hne (ei.trans h.symm)
        exact ⟨k, mem_insert.not.mpr (not_or.mpr ⟨g, hk⟩), he.symm.trans e.symm⟩
      exact ⟨i, mem_insert.not.mpr (not_or.mpr ⟨ei, hi⟩), e.symm⟩
    obtain ⟨l, hl, el⟩ := hf j
    have h : l ≠ u := fun g ↦ e (el.symm.trans ((congrArg Sigma.fst g).trans hu.symm))
    exact ⟨l, mem_insert.not.mpr (not_or.mpr ⟨h, hl⟩), el⟩

private theorem chase (hp : Legal p) {x : Fin n → StarPoint m}
    (hx : cost leaf x (run p x) = 0) (hd : Distinct (used (run p x)))
    (k : ℕ) (hk : n + k < c.total) :
    ∃ (xs : Fin (n + k + 1) → StarPoint m) (A : Finset (Slot c)) (i : Slot c),
      Distinct A ∧ i ∉ A ∧ used (run p xs) = insert i A ∧
      cost leaf xs (run p xs) = 1 + 2 * k ∧
      (∀ b : Fin (n + k + 1) → Slot c, 1 ≤ cost leaf xs b) ∧
      ∀ j ∉ A, ∃ b : Fin (n + k + 1) → Slot c,
        Injective b ∧ used b = insert j A ∧ cost leaf xs b = 1 := by
  induction k with
  | zero =>
    refine ⟨push hub x, used (run p x), _, hd, next_free hp x hk hub, ?_, ?_, ?_, ?_⟩
    · rw [run_push, used_push]
    · rw [run_push, cost_push, center, hx]
      simp
    · intro b
      obtain ⟨u, a, rfl⟩ := Fin.exists_cons b
      rw [cost_push, center]
      exact le_add_of_nonneg_right cost_nonneg
    · intro j hj
      exact ⟨push j (run p x), inj_push.mpr ⟨hj, hp x hk.le⟩, used_push _ _,
        by rw [cost_push, center, hx, add_zero]⟩
  | succ k ih =>
    obtain ⟨xs, A, i, hA, hi, he, hc, hlo, ho⟩ := ih (by omega)
    let y := leaf i.1
    let u := p _ xs (run p xs) y
    have hu : u ∉ used (run p xs) := next_free hp xs hk y
    rw [he, mem_insert, not_or] at hu
    have hne : i.1 ≠ u.1 := fun e ↦ hu.1 (hA u hu.2 i hi e.symm)
    refine ⟨push y xs, insert i A, u, ?_, mem_insert.not.mpr (not_or.mpr hu), ?_, ?_, ?_, ?_⟩
    · exact fun a ha b hb ↦ hA a (fun g ↦ ha (mem_insert_of_mem g))
        b (fun g ↦ hb (mem_insert_of_mem g))
    · rw [run_push, used_push, he]
      rfl
    · rw [run_push, cost_push, hc, Nat.cast_succ]
      change dist (leaf i.1) (leaf u.1) + _ = _
      rw [apart hne]
      ring
    · intro b
      obtain ⟨w, a, rfl⟩ := Fin.exists_cons b
      rw [cost_push]
      exact (hlo a).trans (le_add_of_nonneg_left dist_nonneg)
    intro j hj
    rw [mem_insert, not_or] at hj
    obtain ⟨a, ha, hea, hca⟩ := ho j hj.2
    refine ⟨push i a, inj_push.mpr ⟨?_, ha⟩, ?_, ?_⟩
    · rw [hea, mem_insert, not_or]
      exact ⟨Ne.symm hj.1, hi⟩
    · rw [used_push, hea, insert_comm]
    · rw [cost_push, hca, dist_self, zero_add]

/-- For each fixed vector, either a home prefix defeats all finite factors or the
star chase attains exactly the target. With one leaf the chase stops at the hub. -/
theorem lower [NeZero m] (c : Supply m) (p : Policy (StarPoint m) c) (hp : Legal p) :
    ∃ (n : ℕ) (x : Fin n → StarPoint m) (a : Fin n → Slot c), n ≤ c.total ∧
      Optimal leaf x a ∧
      ((cost leaf x a = 0 ∧ 0 < cost leaf x (run p x)) ∨
       (cost leaf x a = 1 ∧ cost leaf x (run p x) = 2 * m - 1)) := by
  by_cases hz : ∀ {n : ℕ} (x : Fin n → StarPoint m) (a : Fin n → Slot c),
      Injective a → cost leaf x a = 0 → cost leaf x (run p x) = 0
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    have ht : m ≤ c.total := by
      simpa [Supply.total] using
        sum_le_sum (s := univ) (fun i _ ↦ show 1 ≤ c.cap i from c.pos i)
    let n := c.total - m
    have hn : n + m = c.total := Nat.sub_add_cancel ht
    obtain ⟨x, hx, hf⟩ := preload hp hz hn.le
    have hd : Distinct (used (run p x)) := by
      rw [distinct_iff, card_compl, card_slot, used_card (hp x (by omega))]
      have h : (used (run p x))ᶜ.image Sigma.fst = univ := by
        ext j
        obtain ⟨i, hi, hi'⟩ := hf j
        exact iff_of_true (mem_image.mpr ⟨i, mem_compl.mpr hi, hi'⟩) (mem_univ j)
      rw [h, card_fin]
      omega
    obtain ⟨xs, A, i, _, hi, _, hc, hlo, ho⟩ := chase hp hx hd (m - 1) (by omega)
    obtain ⟨a, ha, _, he⟩ := ho i hi
    refine ⟨_, xs, a, room ha, ⟨ha, fun b _ ↦ he.le.trans (hlo b)⟩, Or.inr ⟨he, ?_⟩⟩
    rw [hc, Nat.cast_sub hm, Nat.cast_one]
    ring
  push Not at hz
  obtain ⟨n, x, a, ha, he, h⟩ := hz
  exact ⟨n, x, a, room ha, ⟨ha, fun _ _ ↦ he.le.trans cost_nonneg⟩,
    Or.inl ⟨he, lt_of_le_of_ne cost_nonneg (Ne.symm h)⟩⟩

/-- Any strict factor less than the target fails for this same fixed supply. -/
theorem defeats [NeZero m] (hp : Legal p) {R : ℝ} (hR : R < 2 * m - 1) :
    ∃ (n : ℕ) (x : Fin n → StarPoint m) (a : Fin n → Slot c), n ≤ c.total ∧
      Optimal leaf x a ∧ R * cost leaf x a < cost leaf x (run p x) := by
  obtain ⟨n, x, a, hn, ha, h⟩ := lower c p hp
  refine ⟨n, x, a, hn, ha, ?_⟩
  rcases h with ⟨he, h⟩ | ⟨he, h⟩
  · rwa [he, mul_zero]
  rwa [he, mul_one, h]

end OnlineTransportation.WFA
