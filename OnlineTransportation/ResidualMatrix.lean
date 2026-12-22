module

public import OnlineTransportation.ResidualWalk
public import Mathlib.Data.List.FinRange

/-!
# Building the residual matrix

`matrix` makes one indexed pass over old clients per target. Each pass groups the
parallel arcs by source, recording only a minimizing witness. `matrix_spec` proves
both attainment and the meaning of a missing entry.

The cost semantics counts fixed-budget operations on indexed tables. A sweep has one
initialization and a fixed charge per index, including traversal. A tabulation evaluates
its body once per index, with four extra operations for indexing, storage and loop control.
Function update in a sweep is one indexed write, and function application on a table is
one read. Tables are materialized, including the initial constant rows. Charges are upper
budgets with unused operations padded. There is no charge for proof terms.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Residual
open Function

/-- Value and operation budget of a computation in the indexed table model. -/
structure Counted (α : Type*) where
  out : α
  ops : ℕ

/-- A table is filled once and then available for indexed reads. -/
def tab {m : ℕ} {α : Type*} (f : Fin m → Counted α) : Counted (Fin m → α) :=
  ⟨fun i ↦ (f i).out, 1 + ∑ i, ((f i).ops + 4)⟩

/-- A right-to-left sweep with a uniform per-index budget. -/
def sweep {α β : Type*} (fee : ℕ) (f : α → β → β) (init : Counted β) (L : List α) :
    Counted β :=
  ⟨L.foldr f init.out, init.ops + 1 + L.length * fee⟩

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] {c : Supply m}
  {v : Fin m → X} {x : Fin n → X} {M : Fin n → Slot c}

/-- Offer a row to the cell indexed by its old site. -/
def offer (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c) (w : Fin m)
    (r : Fin n) (T : Fin m → Option (Fin n)) :=
  let u := src M r
  update T u (match T u with
    | none => some r
    | some s => if delta v x M r w < delta v x M s w then some r else some s)

/-- Each offer gets 32 operations. This covers two displacements (two distance
queries and one subtraction each), indexed reads, comparison, update and traversal. -/
def bucket (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c) (w : Fin m)
    (L : List (Fin n)) :=
  sweep 32 (offer v x M w) (tab fun _ ↦ ⟨none, 1⟩) L

/-- Rows are indexed by target, columns by source. -/
def matrix (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c) :=
  tab fun w ↦ bucket v x M w (List.finRange n)

/-- The optional row represents the cheapest arc from u to w. -/
def Represents (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c)
    (L : List (Fin n)) (u w : Fin m) : Option (Fin n) → Prop
  | none => ∀ r ∈ L, src M r ≠ u
  | some s => s ∈ L ∧ src M s = u ∧
      ∀ r ∈ L, src M r = u → delta v x M s w ≤ delta v x M r w

private theorem bucket_spec (L : List (Fin n)) (u w : Fin m) :
    Represents v x M L u w ((bucket v x M w L).out u) := by
  induction L with
  | nil => exact fun _ h ↦ (List.not_mem_nil h).elim
  | cons r L ih =>
    let T := (bucket v x M w L).out
    change Represents v x M _ _ _ (offer v x M w r T u)
    change Represents v x M L u w (T u) at ih
    unfold offer
    by_cases h : u = src M r
    · subst u
      rw [update_self]
      cases e : T (src M r) with
      | none =>
        rw [e] at ih
        refine ⟨List.mem_cons_self, rfl, ?_⟩
        intro t ht he
        rcases List.mem_cons.mp ht with rfl | ht
        · exact le_rfl
        exact (ih t ht he).elim
      | some s =>
        rw [e] at ih
        obtain ⟨hs, he, hl⟩ := ih
        simp only
        split
        · rename_i hlt
          refine ⟨List.mem_cons_self, rfl, ?_⟩
          intro t ht et
          rcases List.mem_cons.mp ht with rfl | ht
          · exact le_rfl
          exact hlt.le.trans (hl t ht et)
        · rename_i hn
          refine ⟨List.mem_cons_of_mem _ hs, he, ?_⟩
          intro t ht et
          rcases List.mem_cons.mp ht with rfl | ht
          · exact le_of_not_gt hn
          exact hl t ht et
    rw [update_of_ne h]
    cases e : T u <;> rw [e] at ih <;> simp_all [Represents, Ne.symm h]

/-- Every nonempty parallel class has a witness valid against all the original arcs. -/
theorem matrix_spec (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c) (u w : Fin m) :
    match (matrix v x M).out w u with
    | none => ∀ r, src M r ≠ u
    | some s => src M s = u ∧ ∀ r, src M r = u → delta v x M s w ≤ delta v x M r w := by
  have h := bucket_spec (M := M) (v := v) (x := x) (List.finRange n) u w
  change Represents v x M _ _ _ ((matrix v x M).out w u) at h
  cases e : (matrix v x M).out w u <;> rw [e] at h <;> simpa [Represents] using h

/-- Exact matrix budget as a function of the number of rows and sites. -/
theorem matrix_ops (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c) :
    (matrix v x M).ops = 1 + m * (1 + m * 5 + 1 + n * 32 + 4) := by
  simp [matrix, bucket, sweep, tab]

end OnlineTransportation.WFA.Residual
