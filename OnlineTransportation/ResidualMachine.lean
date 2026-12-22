module

public import OnlineTransportation.ResidualChoice
public import OnlineTransportation.MatchingBound

/-!
# A stateful implementation of matching WFA

`step` consumes the prefix, counters and an optimal auxiliary matching. `step_spec` proves
the choice, invariant and cost budget. `implements` relates the state machine to the causal
policy model, so all the comparison guarantees apply. No computation scans the slot type.

The model is a unit-cost indexed machine with exact distance queries, real addition,
subtraction, multiplication, comparisons, index arithmetic, counter operations, indexed
reads and writes, branches, and constant-size record and list operations. Charges bound
these operations, with padding. Prefix arrays are retained across calls. The denotational
recursion `machine` describes those saved states. Only one call of `step` is charged per
arrival. No bit-complexity or compiled Lean runtime bound is asserted.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Residual
open Function Finset

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] {c : Supply m}
  {v : Fin m → X} {x : Fin n → X} {γ : ℝ}

/-- The auxiliary matching is indexed by old requests. The counters are indexed by sites. -/
structure State (c : Supply m) (n : ℕ) where
  aux : Fin n → Slot c
  count : Fin m → ℕ

/-- The auxiliary matching is optimal on exactly the actual occupied labels. -/
def Valid (v : Fin m → X) (x : Fin n → X) (a : Fin n → Slot c) (s : State c n) : Prop :=
  Injective s.aux ∧ cost v x s.aux = W v x (used s.aux) ∧
  used s.aux = used a ∧ Packed (used s.aux) s.count

/-- Per-step budget for n old rows. Besides the matrix, solver and final site sweep,
allow 16 operations per prefix entry including the new one (copy, reindex and append),
16 per displaced row (two traversals with indexed reads and writes), and 16 fixed
operations for the counter increment, result and control. -/
def operations (n m : ℕ) : ℕ :=
  1 + m * (1 + m * 5 + 1 + n * 32 + 4) +
    (1 + m * 8 + (m - 1) * (1 + m * (2 + m * 32 + 4) + 2)) +
    (2 + m * 32) + 16 * (n + 1) + 16 * (m - 1) + 16

/-- A uniform bound in the arrival index and the number of sites. -/
theorem operation_bound (n m : ℕ) (hm : 1 ≤ m) :
    operations n m ≤ 256 * ((n + 1) * m + m ^ 3) := by
  have h₁ : m ≤ m ^ 2 := by nlinarith
  have h₂ : m ^ 2 ≤ m ^ 3 := by nlinarith [Nat.mul_le_mul_right (m ^ 2) hm]
  have h₃ : n ≤ n * m := by simpa using Nat.mul_le_mul_left n hm
  have h₄ := Nat.mul_le_mul_right (1 + m * (2 + m * 32 + 4) + 2) (Nat.sub_le m 1)
  unfold operations
  linarith [Nat.sub_le m 1, Nat.zero_le (n * m)]

variable [NeZero m]

/-- Sequence two materialized stages. Charge the first once, however many indexed
reads the second stage makes from its result. -/
def Counted.thenDo {α β : Type*} (a : Counted α) (f : α → Counted β) : Counted β :=
  let b := f a.out
  ⟨b.out, a.ops + b.ops⟩

/-- Apply the winning path to the auxiliary table and advance the one counter.
No old online decision is written here. -/
def augment (s : State c n) (path : Label n) (i : Slot c) :
    Counted (Slot c × State c (n + 1)) :=
  let L := path.rows
  ⟨(i, ⟨lift s.aux L i, bump s.count i.1⟩),
    16 * (n + 1) + 16 * L.length + 16⟩

/-- Produce the final distance and witness table for the current state. -/
def paths (v : Fin m → X) (x : Fin n → X) (s : State c n) (y : X) :=
  solve v x s.aux y (m - 1)

/-- Look up the path for the winning label during the last site scan. -/
def select (γ : ℝ) (v : Fin m → X) (s : State c n) (y : X) (d : Fin m → Label n) :
    Counted (Slot c × Label n) :=
  let a := choose c s.count (key γ v y d)
  let i := a.out.getD ⟨0, 0, c.pos 0⟩
  ⟨(i, d i.1), a.ops⟩

/-- Compute the decision and its witnessing path without changing the matching.
The default label is unreachable on an admissible arrival. -/
def propose (γ : ℝ) (v : Fin m → X) (x : Fin n → X) (s : State c n) (y : X) :
    Counted (Slot c × Label n) :=
  (paths v x s y).thenDo (select γ v s y)

/-- Emit the selected label and save the rotated auxiliary matching. -/
def step (γ : ℝ) (v : Fin m → X) (x : Fin n → X) (s : State c n) (y : X) :
    Counted (Slot c × State c (n + 1)) :=
  (propose γ v x s y).thenDo fun z ↦ augment s z.2 z.1

/-- The online output is one fresh label. Only the auxiliary matching rotates. -/
theorem step_spec {a : Fin n → Slot c} {s : State c n} (h : Valid v x a s)
    (hn : n < c.total) (γ : ℝ) (y : X) :
    ∃ (i : Slot c) (s' : State c (n + 1)) (k : ℕ), step γ v x s y = ⟨(i, s'), k⟩ ∧
      Best γ v x (used a) y i ∧ Valid v (push y x) (push i a) s' ∧ k ≤ operations n m := by
  obtain ⟨hM, ho, hu, hp⟩ := h
  let d := solve v x s.aux y (m - 1)
  let f := key γ v y d.out
  obtain ⟨i, he, hi, hc, hl⟩ := choose_spec hp f (by rwa [used_card hM])
  obtain ⟨_, hj, hj', hcost⟩ := residual hM ho y i hi
  have hlen := (bounded v x s.aux y (m - 1) i.1).1
  have hbest := (best_iff hM ho γ y i hi).mpr hl
  have hfee : (choose c s.count f).ops = 2 + m * 32 := by simp [choose, sweep]
  change (choose c s.count (key γ v y (solve v x s.aux y (m - 1)).out)).out = some i at he
  simp only [step, propose, paths, select, Counted.thenDo, he, Option.getD_some, augment]
  unfold bellman at hj'
  refine ⟨_, _, _, rfl, hu ▸ hbest, ⟨hj, ?_, ?_, ?_⟩, ?_⟩
  · rw [hj']
    exact hcost
  · rw [hj', used_push, hu]
  · rw [hj']
    exact hp.step i hc
  · change d.ops + (choose c s.count f).ops + (16 * (n + 1) +
      16 * (bellman v x s.aux y (m - 1) i.1).rows.length + 16) ≤ _
    unfold d operations
    rw [solve_ops, hfee]
    omega

/-- Saved state after the prefix. -/
def machine (γ : ℝ) (v : Fin m → X) (c : Supply m) :
    {n : ℕ} → (Fin n → X) → State c n
  | 0, _ => ⟨Fin.elim0, fun _ ↦ 0⟩
  | _ + 1, x =>
    let z := Fin.tail x
    (step γ v z (machine γ v c z) (x 0)).out.2

/-- Policy induced by the state machine. -/
def policy (γ : ℝ) (v : Fin m → X) (c : Supply m) : Policy X c :=
  fun _ x _ y ↦ (step γ v x (machine γ v c x) y).out.1

/-- The empty matching initializes the invariant, preserved at every extension. -/
theorem invariant (γ : ℝ) (v : Fin m → X) (c : Supply m) (x : Fin n → X) (hn : n ≤ c.total) :
    Valid v x (run (policy γ v c) x) (machine γ v c x) := by
  induction x using Fin.consInduction with
  | elim0 =>
    have hi : Injective (Fin.elim0 : Fin 0 → Slot c) := injective_of_subsingleton _
    obtain ⟨M, _, _, he⟩ := attain_W v Fin.elim0 hi
    refine ⟨hi, ?_, rfl, ?_⟩
    · change cost v Fin.elim0 (Fin.elim0 : Fin 0 → Slot c) =
        W v Fin.elim0 (used (Fin.elim0 : Fin 0 → Slot c))
      rw [← he, empty_cost, empty_cost]
    intro i
    simp [machine, used]
  | cons y x ih =>
    obtain ⟨i, s, k, ht, _, hs, _⟩ := step_spec (ih (Nat.le_of_succ_le hn)) hn γ y
    change Valid v (push y x) (run _ (push y x)) (machine γ v c (push y x))
    rw [run_push, machine]
    simp only [push, Fin.tail_cons, Fin.cons_zero, policy, ht]
    exact hs

/-- One deterministic minimizing policy, implemented with a per-arrival budget.
The universal guarantees apply to the first projection of this result. -/
theorem implements (γ : ℝ) (v : Fin m → X) (c : Supply m) :
    Minimizes γ v (policy γ v c) ∧
      ∀ (n : ℕ) (x : Fin n → X), n < c.total → ∀ y : X,
        (step γ v x (machine γ v c x) y).ops ≤ 256 * ((n + 1) * m + m ^ 3) := by
  constructor
  · intro n x hn y
    obtain ⟨i, s, k, ht, hi, _, _⟩ := step_spec (invariant γ v c x hn.le) hn γ y
    rw [policy, ht]
    exact hi
  intro n x hn y
  obtain ⟨i, s, k, ht, _, _, hk⟩ := step_spec (invariant γ v c x hn.le) hn γ y
  rw [ht]
  exact hk.trans (operation_bound n m (Nat.pos_of_ne_zero (NeZero.ne m)))

end OnlineTransportation.WFA.Residual
