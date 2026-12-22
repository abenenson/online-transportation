module

public import OnlineTransportation.Model
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Matching work functions

Rows and slots are labelled even at coincident points. The current request has index zero.
The score is the finite-weight matching rule of Koutsoupias and Nanavati (WAOA 2003).
`exists_minimizing` fixes one policy for all prefixes. `exists_optimal` concerns a single
offline instance. Auxiliary rematchings in `W` have no effect on the definition of `run`.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA
open Finset Function

variable {m n : ℕ} {X : Type*} {c : Supply m}

/-- Each copy has a separate label, even at a site of very large capacity. -/
abbrev Slot (c : Supply m) := Σ j, Fin (c.cap j)

/-- Add the newest entry at index zero. -/
abbrev push {α : Type*} (y : α) (x : Fin n → α) : Fin (n + 1) → α := Fin.cons y x

/-- Occupied labels. -/
def used (a : Fin n → Slot c) : Finset (Slot c) := univ.image a

/-- Occupied sites. -/
def support (a : Fin n → Slot c) : Finset (Fin m) := (used a).image Sigma.fst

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

/-- The minimum is global over injections, with no prescribed image. -/
def Optimal (v : Fin m → X) (x : Fin n → X) (a : Fin n → Slot c) : Prop :=
  Injective a ∧ ∀ b : Fin n → Slot c, Injective b → cost v x a ≤ cost v x b

/-- Exact work on prescribed columns. Only feasible images are queried. -/
def W (v : Fin m → X) (x : Fin n → X) (A : Finset (Slot c)) : ℝ :=
  sInf (cost v x '' {a : Fin n → Slot c | Injective a ∧ used a = A})

/-- Matching work plus immediate cost. -/
def score (γ : ℝ) (v : Fin m → X) (x : Fin n → X) (A : Finset (Slot c)) (y : X)
    (i : Slot c) : ℝ := dist y (v i.1) + γ * W v (push y x) (insert i A)

/-- All minimizing ties are allowed. -/
def Best (γ : ℝ) (v : Fin m → X) (x : Fin n → X) (A : Finset (Slot c)) (y : X)
    (i : Slot c) : Prop :=
  i ∉ A ∧ ∀ k ∉ A, score γ v x A y i ≤ score γ v x A y k

/-- The policy minimizes at every reachable transition. -/
def Minimizes (γ : ℝ) (v : Fin m → X) (p : Policy X c) : Prop :=
  ∀ {n : ℕ} (x : Fin n → X), n < c.total → ∀ y, Best γ v x (used (run p x)) y
    (p n x (run p x) y)

variable {v : Fin m → X} {x : Fin n → X} {a : Fin n → Slot c} {γ : ℝ} {p : Policy X c}

theorem card_slot (c : Supply m) : Fintype.card (Slot c) = c.total := by
  simp [Slot, Supply.total]

theorem mem_used {i : Slot c} : i ∈ used a ↔ i ∈ Set.range a := by
  simp [used, Set.mem_range]

theorem used_push (i : Slot c) (a : Fin n → Slot c) :
    used (push i a) = insert i (used a) := by
  ext k
  simp only [mem_insert, mem_used, push, Fin.range_cons, Set.mem_insert_iff]

theorem inj_push {i : Slot c} :
    Injective (push i a) ↔ i ∉ used a ∧ Injective a := by
  rw [mem_used]
  exact Fin.cons_injective_iff

omit [PseudoMetricSpace X] in
theorem run_push (p : Policy X c) (x : Fin n → X) (y : X) :
    run p (push y x) = push (p n x (run p x) y) (run p x) := by
  rw [run]
  simp only [push, Fin.tail_cons, Fin.cons_zero]

theorem cost_push (y : X) (i : Slot c) :
    cost v (push y x) (push i a) = dist y (v i.1) + cost v x a := by
  simp [cost, Fin.sum_univ_succ, push]

theorem cost_nonneg : 0 ≤ cost v x a :=
  sum_nonneg fun _ _ ↦ dist_nonneg

theorem used_card (ha : Injective a) : (used a).card = n := by
  rw [used, card_image_of_injective _ ha, card_fin]

theorem room (ha : Injective a) : n ≤ c.total := by
  simpa only [Fintype.card_fin, card_slot] using Fintype.card_le_of_injective a ha

theorem feasible (hn : n ≤ c.total) : ∃ a : Fin n → Slot c, Injective a := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le
    (α := Fin n) (β := Slot c) (by rwa [Fintype.card_fin, card_slot])
  exact ⟨e, e.injective⟩

theorem attain {α : Type*} [Finite α] (f : α → ℝ) {s : Set α} (h : s.Nonempty) :
    ∃ a ∈ s, f a = sInf (f '' s) ∧ ∀ b ∈ s, f a ≤ f b := by
  obtain ⟨a, ha, hl⟩ := Set.exists_min_image s f (Set.toFinite s) h
  refine ⟨a, ha, Eq.symm (IsLeast.csInf_eq ⟨⟨a, ha, rfl⟩, ?_⟩), hl⟩
  rintro _ ⟨b, hb, rfl⟩
  exact hl b hb

/-- Exact work has a minimizing bijection onto every feasible image. -/
theorem attain_W (v : Fin m → X) (x : Fin n → X) (ha : Injective a) :
    ∃ M : Fin n → Slot c, Injective M ∧ used M = used a ∧ cost v x M = W v x (used a) := by
  obtain ⟨M, ⟨hM, he⟩, h, _⟩ := attain (cost v x)
    (s := {b : Fin n → Slot c | Injective b ∧ used b = used a}) ⟨a, ha, rfl⟩
  exact ⟨M, hM, he, h⟩

theorem W_le (ha : Injective a) : W v x (used a) ≤ cost v x a := by
  obtain ⟨M, _, hM, hl⟩ := attain (cost v x)
    (s := {b : Fin n → Slot c | Injective b ∧ used b = used a}) ⟨a, ha, rfl⟩
  exact hM.ge.trans (hl a ⟨ha, rfl⟩)

/-- There is an offline optimum at every admissible stopping time. -/
theorem exists_optimal (v : Fin m → X) (c : Supply m) (x : Fin n → X) (hn : n ≤ c.total) :
    ∃ a : Fin n → Slot c, Optimal v x a := by
  obtain ⟨a, ha, _, hl⟩ := attain (cost v x)
    (s := {b : Fin n → Slot c | Injective b}) (feasible hn)
  exact ⟨a, ha, hl⟩

theorem exists_best (γ : ℝ) (v : Fin m → X) (x : Fin n → X) (a : Fin n → Slot c)
    (y : X) (hn : n < c.total) : ∃ i, Best γ v x (used a) y i := by
  have h : (used a).card < (univ : Finset (Slot c)).card := by
    rw [card_univ, card_slot]
    exact card_image_le.trans_lt (by rwa [card_fin])
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card h
  obtain ⟨i, hi, hl⟩ := Set.exists_min_image {i | i ∉ used a} (score γ v x (used a) y)
    (Set.toFinite _) ⟨k, hk⟩
  exact ⟨i, hi, hl⟩

/-- Freeness at each reachable transition suffices for global legality. -/
theorem Minimizes.legal (hp : Minimizes γ v p) : Legal p := by
  intro n x
  induction x using Fin.consInduction with
  | elim0 => exact fun _ ↦ injective_of_subsingleton _
  | cons y x ih =>
    intro hn
    rw [run_push, inj_push]
    exact ⟨(hp x hn y).1, ih (Nat.le_of_succ_le hn)⟩

/-- Fix all ties before the first request, independently of the horizon. -/
theorem exists_minimizing [NeZero m] (v : Fin m → X) (c : Supply m) (γ : ℝ) :
    ∃ p : Policy X c, Legal p ∧ Minimizes γ v p := by
  let p : Policy X c := fun n x a y ↦
    if hn : n < c.total then (exists_best γ v x a y hn).choose else ⟨0, 0, c.pos 0⟩
  have hp : Minimizes γ v p := by
    intro n x hn y
    dsimp only [p]
    rw [dite_eq_left hn]
    exact (exists_best γ v x _ y hn).choose_spec
  exact ⟨p, hp.legal, hp⟩

end OnlineTransportation.WFA
