module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Online transportation

We follow the prefix convention of Jeang (2026), §1. A policy sees the requests and
assignments so far, and the new distance vector. Lists are newest first, so a chronological
prefix is a list suffix. The comparison includes every feasible offline assignment.
-/

@[expose] public section
noncomputable section

namespace OnlineTransportation
open Finset

variable {m : ℕ}

/-- Known distances between the distinct sites. -/
structure Sites (m : ℕ) where
  d : Fin m → Fin m → ℝ
  self : ∀ i, d i i = 0
  symm : ∀ i j, d i j = d j i
  pos : ∀ i j, i ≠ j → 0 < d i j
  tri : ∀ i j k, d i k ≤ d i j + d j k

/-- A request reveals exactly its distances to the sites. -/
structure Request (D : Sites m) where
  x : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ x i
  upper : ∀ i j, x i ≤ x j + D.d j i
  lower : ∀ i j, D.d i j ≤ x i + x j

/-- A positive supply at each site, fixed before the first arrival. -/
structure Supply (m : ℕ) where
  cap : Fin m → ℕ
  pos : ∀ i, 0 < cap i

variable {D : Sites m}

/-- Total number of slots. -/
def Supply.total (c : Supply m) : ℕ := ∑ i, c.cap i

/-- Feasibility counts occurrences, including repeated assignments to one site. -/
def Supply.Fits (c : Supply m) (a : List (Fin m)) : Prop := ∀ i, a.count i ≤ c.cap i

/-- Sites with at least one unused slot. -/
def Supply.free (c : Supply m) (a : List (Fin m)) : Finset (Fin m) :=
  univ.filter fun i ↦ a.count i < c.cap i

/-- A deterministic decision based on the observed history. -/
abbrev Policy (D : Sites m) := List (Request D) → List (Fin m) → Request D → Fin m

/-- The actual assignment history. Earlier decisions are irrevocable by construction. -/
def run (p : Policy D) : List (Request D) → List (Fin m)
  | [] => []
  | x :: xs => p xs (run p xs) x :: run p xs

/-- Total distance of paired occurrences, used on lists of equal length. -/
def cost : List (Request D) → List (Fin m) → ℝ
  | x :: xs, i :: a => x.x i + cost xs a
  | _, _ => 0

/-- The policy can always serve the next request through the entire horizon. -/
def Legal (c : Supply m) (p : Policy D) : Prop :=
  ∀ xs : List (Request D), xs.length ≤ c.total → c.Fits (run p xs)

/-- Strict multiplicative guarantee on every prefix with a single policy. -/
def Competitive (c : Supply m) (p : Policy D) (R : ℝ) : Prop :=
  Legal c p ∧ ∀ xs : List (Request D), xs.length ≤ c.total → ∀ a : List (Fin m),
    a.length = xs.length → c.Fits a → cost xs (run p xs) ≤ R * cost xs a

/-- The target for the structured families. -/
def target (m : ℕ) : ℝ := 2 * (m : ℝ) - 1

theorem Sites.nonneg (D : Sites m) (i j : Fin m) : 0 ≤ D.d i j := by
  by_cases h : i = j
  · rw [h, D.self]
  exact (D.pos i j h).le

/-- A request on a site, used for zero-cost padding. -/
def Sites.row (D : Sites m) (i : Fin m) : Request D where
  x := D.d i
  nonneg := D.nonneg i
  upper j k := D.tri i k j
  lower j k := by simpa only [D.symm j i] using D.tri j i k

/-- Restrict an arbitrary ambient metric to distinct sites. -/
def ambient {X : Type*} [MetricSpace X] (v : Fin m ↪ X) : Sites m where
  d i j := dist (v i) (v j)
  self _ := dist_self _
  symm _ _ := dist_comm _ _
  pos _ _ h := dist_pos.mpr (v.injective.ne h)
  tri _ _ _ := dist_triangle _ _ _

/-- No geometric restriction on the point relative to the chosen site family. -/
def arrival {X : Type*} [MetricSpace X] (v : Fin m ↪ X) (x : X) : Request (ambient v) where
  x i := dist x (v i)
  nonneg _ := dist_nonneg
  upper _ _ := dist_triangle _ _ _
  lower _ _ := dist_triangle_left _ _ _

@[simp] theorem run_length (p : Policy D) (xs) : (run p xs).length = xs.length := by
  induction xs <;> simp_all [run]

/-- Later arrivals only extend the output history. -/
theorem run_suffix (p : Policy D) (xs ys) : run p xs <:+ run p (ys ++ xs) := by
  induction ys with
  | nil => simp
  | cons y ys ih => exact ih.trans (List.suffix_cons _ _)

theorem counts (a : List (Fin m)) : ∑ i, a.count i = a.length := by
  simpa using Multiset.sum_count_eq_card (s := univ) (m := (a : Multiset (Fin m))) (fun _ _ ↦ mem_univ _)

variable {c : Supply m} {a : List (Fin m)} {i : Fin m}

@[simp] theorem Supply.mem_free : i ∈ c.free a ↔ a.count i < c.cap i := by
  simp [Supply.free]

theorem Supply.available (h : a.length < c.total) : (c.free a).Nonempty := by
  by_contra hn
  exact h.not_ge ((sum_le_sum (s := univ) fun i _ ↦
    le_of_not_gt fun hi ↦ hn ⟨i, Supply.mem_free.mpr hi⟩).trans_eq (counts a))

theorem Supply.Fits.cons (ha : c.Fits a) (hi : i ∈ c.free a) : c.Fits (i :: a) := by
  intro j
  by_cases h : i = j
  · subst j
    simpa [Nat.succ_le_iff] using (Supply.mem_free.mp hi)
  simpa [List.count_cons, h] using ha j

theorem Supply.Fits.full (ha : c.Fits a) (hl : a.length = c.total) (i : Fin m) :
    a.count i = c.cap i := by
  refine (ha i).eq_of_not_lt fun hi ↦ ?_
  exact (sum_lt_sum (s := univ) (fun j _ ↦ ha j) ⟨i, mem_univ _, hi⟩).ne
    ((counts a).trans hl)

/-- Offline optimality without division, including at cost zero. -/
def Optimal (c : Supply m) (xs : List (Request D)) (a : List (Fin m)) : Prop :=
  a.length = xs.length ∧ c.Fits a ∧
    ∀ b : List (Fin m), b.length = xs.length → c.Fits b → cost xs a ≤ cost xs b

theorem exists_optimal (c : Supply m) (xs : List (Request D)) (h : xs.length ≤ c.total) :
    ∃ a, Optimal c xs a := by
  let s := {a : List (Fin m) | a.length = xs.length ∧ c.Fits a}
  have hf : s.Finite := (List.finite_length_eq _ _).subset fun _ ha ↦ ha.1
  have hn : s.Nonempty := by
    change ∃ a : List (Fin m), a.length = xs.length ∧ c.Fits a
    clear s hf
    induction xs with
    | nil => exact ⟨[], rfl, fun i ↦ by simp⟩
    | cons x xs ih =>
      simp only [List.length_cons] at h
      obtain ⟨a, ha, hb⟩ := ih (by omega)
      obtain ⟨i, hi⟩ := Supply.available (a := a) (c := c) (by omega)
      exact ⟨i :: a, by simp [ha], hb.cons hi⟩
  obtain ⟨a, ha, hb⟩ := s.exists_min_image (cost xs) hf hn
  exact ⟨a, ha.1, ha.2, fun b hl hc ↦ hb b ⟨hl, hc⟩⟩

/-- A ranking uses the least label among the minimizers, independently of history. -/
def leastBest (F : Finset (Fin m)) (h : F.Nonempty) (f : Fin m → ℝ) : Fin m :=
  (F.filter fun i ↦ ∀ j ∈ F, f i ≤ f j).min' (by
    obtain ⟨i, hi, hj⟩ := F.exists_min_image f h
    exact ⟨i, mem_filter.mpr ⟨hi, hj⟩⟩)

theorem leastBest_spec (F : Finset (Fin m)) (h : F.Nonempty) (f : Fin m → ℝ) :
    leastBest F h f ∈ F ∧ ∀ j ∈ F, f (leastBest F h f) ≤ f j :=
  mem_filter.mp (min'_mem _ _)

/-- A rule with no information about the past beyond vacancy indicators. -/
structure Rule (D : Sites m) where
  pick : (F : Finset (Fin m)) → F.Nonempty → Request D → Fin m
  mem : ∀ F h x, pick F h x ∈ F

/-- Unreachable calls after all slots fill are given a fixed default. -/
def Rule.policy [NeZero m] (r : Rule D) (c : Supply m) : Policy D :=
  fun _ a x ↦ if h : (c.free a).Nonempty then r.pick _ h x else 0

theorem Rule.legal [NeZero m] (r : Rule D) (c : Supply m) : Legal c (r.policy c) := by
  intro xs h
  induction xs with
  | nil => exact fun i ↦ by simp [run]
  | cons x xs ih =>
    simp only [List.length_cons] at h
    have hn := Supply.available (c := c) (a := run (r.policy c) xs) (by simpa)
    rw [run]
    apply (ih (by omega)).cons
    simpa only [Rule.policy, dite_eq_left hn] using r.mem _ hn x

/-- With a single site every legal policy is optimal. -/
theorem singleton {D : Sites 1} (c : Supply 1) (p : Policy D) (h : Legal c p) :
    Competitive c p 1 := by
  refine ⟨h, fun xs _ a ha _ ↦ ?_⟩
  have eq : run p xs = a := List.ext_get (by simp [ha]) fun _ _ _ ↦ Subsingleton.elim _ _
  simp [eq]

end OnlineTransportation
