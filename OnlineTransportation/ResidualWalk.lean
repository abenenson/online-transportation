module

public import OnlineTransportation.MatchingExchange
public import Mathlib.Data.List.Nodup

/-!
# Signed residual paths on the sites

A walk ending at a given site is specified by its displacement witnesses, last arc
first. Each old row determines the source of its arc. Parallel arcs are allowed.
`lift_path` rotates distinct rows through labelled slots. `cycle` closes such a
rotation without adding a row and tests it against the old work optimum.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Residual
open Function Finset

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] {c : Supply m}
  {v : Fin m → X} {x : Fin n → X} {M : Fin n → Slot c}

/-- Source site of a displacement. -/
def src (M : Fin n → Slot c) (r : Fin n) := (M r).1

/-- Signed cost of moving old row r to site w. -/
def delta (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c) (r : Fin n) (w : Fin m) :=
  dist (x r) (v w) - dist (x r) (v (src M r))

/-- The start of a walk, with a specified terminal site. -/
def start (M : Fin n → Slot c) : List (Fin n) → Fin m → Fin m
  | [], w => w
  | r :: L, _ => start M L (src M r)

/-- Sum of displacement costs, excluding the new row. -/
def walk (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c) :
    List (Fin n) → Fin m → ℝ
  | [], _ => 0
  | r :: L, w => walk v x M L (src M r) + delta v x M r w

/-- Cost including the virtual source edge. -/
def route (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c) (y : X)
    (L : List (Fin n)) (w : Fin m) := dist y (v (start M L w)) + walk v x M L w

/-- Slot gained by the new row when the last displacement uses i. -/
def first (M : Fin n → Slot c) : List (Fin n) → Slot c → Slot c
  | [], i => i
  | r :: L, _ => first M L (M r)

/-- Update only the displaced rows, from the beginning of the path to the end. -/
def rotate (M : Fin n → Slot c) : List (Fin n) → Slot c → Fin n → Slot c
  | [], _ => M
  | r :: L, i => update (rotate M L (M r)) r i

/-- The auxiliary matching after augmenting at a specified label. -/
def lift (M : Fin n → Slot c) (L : List (Fin n)) (i : Slot c) :=
  push (first M L i) (rotate M L i)

variable {L : List (Fin n)} {i : Slot c}

theorem start_first (M : Fin n → Slot c) (L : List (Fin n)) (i : Slot c) :
    (first M L i).1 = start M L i.1 := by
  induction L generalizing i with
  | nil => rfl
  | cons r L ih => exact ih (M r)

private theorem untouched {r : Fin n} (h : r ∉ L) : rotate M L i r = M r := by
  induction L generalizing i with
  | nil => rfl
  | cons s L ih =>
    rw [List.mem_cons, not_or] at h
    rw [rotate, update_of_ne h.1, ih h.2]

private theorem replace_sum (f : Fin n → Slot c → ℝ) (M : Fin n → Slot c)
    (r : Fin n) (i : Slot c) :
    (∑ s, f s (update M r i s)) = (∑ s, f s (M s)) + (f r i - f r (M r)) := by
  rw [← sum_erase_add _ _ (mem_univ r), ← sum_erase_add univ (fun s ↦ f s (M s)) (mem_univ r),
    update_self]
  have h : (∑ s ∈ univ.erase r, f s (update M r i s)) = ∑ s ∈ univ.erase r, f s (M s) :=
    sum_congr rfl fun s hs ↦ by rw [update_of_ne (mem_erase.mp hs).1]
  rw [h]
  ring

private theorem columns (h : L.Nodup) (i : Slot c) (f : Slot c → ℝ) :
    f (first M L i) + (∑ r, f (rotate M L i r)) = f i + ∑ r, f (M r) := by
  induction L generalizing i with
  | nil => rfl
  | cons r L ih =>
    obtain ⟨hr, hl⟩ := List.nodup_cons.mp h
    rw [first, rotate, replace_sum (fun _ ↦ f), untouched hr]
    linarith only [ih hl (M r)]

private theorem rotate_cost (h : L.Nodup) (i : Slot c) :
    cost v x (rotate M L i) = cost v x M + walk v x M L i.1 := by
  induction L generalizing i with
  | nil => simp [rotate, walk]
  | cons r L ih =>
    obtain ⟨hr, hl⟩ := List.nodup_cons.mp h
    have e := replace_sum (fun s k ↦ dist (x s) (v k.1)) (rotate M L (M r)) r i
    rw [untouched hr] at e
    rw [rotate, walk, delta, src, ← add_assoc, ← ih hl]
    exact e

private theorem contained {k : ℕ} {P : Fin k → Slot c}
    (h : ∀ f : Slot c → ℝ, (∑ r, f (M r)) ≤ ∑ r, f (P r)) : used M ⊆ used P := by
  intro i hi
  obtain ⟨r, rfl⟩ := mem_used.mp hi
  by_contra hr
  let f : Slot c → ℝ := fun u ↦ if u ∈ used P then 0 else 1
  have hl := single_le_sum (s := univ) (f := fun r ↦ f (M r))
    (fun _ _ ↦ by unfold f; split <;> norm_num) (mem_univ r)
  have hz : (∑ s, f (P s)) = 0 := sum_eq_zero fun s _ ↦
    ite_eq_left (mem_used.mpr ⟨s, rfl⟩)
  have hu := (hl.trans (h f)).trans_eq hz
  norm_num [f, hr] at hu

/-- Distinct displacement witnesses suffice, even for revisits to the same site. -/
theorem lift_path (hM : Injective M) (h : L.Nodup) (hi : i ∉ used M) (y : X) :
    Injective (lift M L i) ∧ used (lift M L i) = insert i (used M) ∧
    cost v (push y x) (lift M L i) = cost v x M + route v x M y L i.1 := by
  have hsub : used (push i M) ⊆ used (lift M L i) := by
    apply contained
    intro f
    simp only [lift, push, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    exact (columns h i f).ge
  rw [used_push] at hsub
  have hc := cover (by rw [card_insert_of_notMem hi, used_card hM]) hsub
  refine ⟨hc.1, hc.2, ?_⟩
  rw [lift, cost_push, start_first, rotate_cost h, route]
  ring

theorem start_append (M : Fin n → Slot c) (A B : List (Fin n)) (w : Fin m) :
    start M (A ++ B) w = start M B (start M A w) := by
  induction A generalizing w with
  | nil => rfl
  | cons r A ih => exact ih (src M r)

theorem walk_append (A B : List (Fin n)) (w : Fin m) :
    walk v x M (A ++ B) w = walk v x M B (start M A w) + walk v x M A w := by
  induction A generalizing w with
  | nil => simp [walk, start]
  | cons r A ih => rw [List.cons_append, walk, ih, start, walk, add_assoc]

private theorem first_last (M : Fin n → Slot c) (A : List (Fin n)) (r : Fin n) (i : Slot c) :
    first M (A ++ [r]) i = M r := by
  induction A generalizing i with
  | nil => rfl
  | cons s A ih => exact ih (M s)

/-- A closed path with distinct rows rotates labels without changing the image. -/
theorem cycle (hM : Injective M) (ho : cost v x M = W v x (used M))
    (A : List (Fin n)) (r : Fin n) (h : (A ++ [r]).Nodup) :
    0 ≤ walk v x M (A ++ [r]) (src M r) := by
  have hsub : used M ⊆ used (rotate M (A ++ [r]) (M r)) := by
    apply contained
    intro f
    have e := columns (M := M) h (M r) f
    rw [first_last] at e
    exact (add_left_cancel e).ge
  obtain ⟨hi, hu⟩ := cover (used_card hM) hsub
  have he := W_le (x := x) (v := v) hi
  rw [hu, ← ho, rotate_cost h] at he
  exact (le_add_iff_nonneg_right _).mp he

end OnlineTransportation.WFA.Residual
