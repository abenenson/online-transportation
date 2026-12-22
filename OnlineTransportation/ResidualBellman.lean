module

public import OnlineTransportation.ResidualMatrix

/-!
# Synchronous Bellman–Ford with displacement witnesses

`recurrence` proves both directions of the relaxation rule using the compressed matrix.
`bounded` identifies the optimum over all walks within the round limit, including
walks with repeated sites. Retaining the incumbent on ties gives minimum hop count.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Residual
open Function

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] {c : Supply m}
  {v : Fin m → X} {x : Fin n → X} {M : Fin n → Slot c}

/-- Constant-size label with a pointer to a shared list of witnesses. -/
structure Label (n : ℕ) where
  val : ℝ
  rows : List (Fin n)

/-- Extend a previous-round path by one displacement. -/
def extend (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c)
    (d : Fin m → Label n) (w : Fin m) (r : Fin n) : Label n :=
  ⟨(d (src M r)).val + delta v x M r w, r :: (d (src M r)).rows⟩

/-- One source of the relaxation. Missing arcs do nothing and ties preserve the incumbent. -/
def trial (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c)
    (T : Fin m → Option (Fin n)) (d : Fin m → Label n) (w u : Fin m) (z : Label n) :=
  match T u with
  | none => z
  | some r =>
    let a := extend v x M d w r
    if a.val < z.val then a else z

/-- A target scans all sources. The allowance covers one matrix lookup, a displacement,
the previous label read, addition, comparison, list cons, record construction and control. -/
def relax (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c)
    (T : Fin m → Option (Fin n)) (d : Fin m → Label n) (w : Fin m) (U : List (Fin m)) :=
  sweep 32 (trial v x M T d w) ⟨d w, 1⟩ U

/-- Each round reads a completed previous table. The matrix is built outside this recursion. -/
def rounds (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c) (y : X)
    (E : Fin m → Fin m → Option (Fin n)) : ℕ → Counted (Fin m → Label n)
  | 0 => tab fun w ↦ ⟨⟨dist y (v w), []⟩, 4⟩
  | k + 1 =>
    let d := rounds v x M y E k
    let a := tab fun w ↦ relax v x M (E w) d.out w (List.finRange m)
    ⟨a.out, d.ops + a.ops + 2⟩

/-- The distance table and the complete budget for matrix construction and relaxation. -/
def solve (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c) (y : X) (k : ℕ) :=
  let E := matrix v x M
  let d := rounds v x M y E.out k
  Counted.mk d.out (E.ops + d.ops)

/-- Distance and path at each site after k rounds. -/
def bellman (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c) (y : X) (k : ℕ) :=
  (solve v x M y k).out

variable {d : Fin m → Label n} {w : Fin m} {y : X}

private theorem trial_spec (u : Fin m) (z : Label n) :
    let a := trial v x M ((matrix v x M).out w) d w u z
    (a = z ∨ (∃ r, a = extend v x M d w r) ∧ a.val < z.val) ∧
      ∀ r, src M r = u → a.val ≤ (extend v x M d w r).val := by
  have h := matrix_spec v x M u w
  unfold trial
  cases e : (matrix v x M).out w u with
  | none =>
    rw [e] at h
    exact ⟨Or.inl rfl, fun r hr ↦ (h r hr).elim⟩
  | some s =>
    rw [e] at h
    obtain ⟨hs, hl⟩ := h
    have he : ∀ r, src M r = u → (extend v x M d w s).val ≤ (extend v x M d w r).val := by
      intro r hr
      simp only [extend, hs, hr]
      exact add_le_add_right (hl r hr) _
    dsimp only
    split
    · rename_i hlt
      exact ⟨Or.inr ⟨⟨s, rfl⟩, hlt⟩, he⟩
    · rename_i hn
      exact ⟨Or.inl rfl, fun r hr ↦ (le_of_not_gt hn).trans (he r hr)⟩

private theorem relax_spec (U : List (Fin m)) :
    let a := (relax v x M ((matrix v x M).out w) d w U).out
    a.val ≤ (d w).val ∧
      (a = d w ∨ (∃ r, a = extend v x M d w r) ∧ a.val < (d w).val) ∧
      ∀ r, src M r ∈ U → a.val ≤ (extend v x M d w r).val := by
  induction U with
  | nil => exact ⟨le_rfl, Or.inl rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons u U ih =>
    let z := (relax v x M ((matrix v x M).out w) d w U).out
    let a := trial v x M ((matrix v x M).out w) d w u z
    obtain ⟨h₀, h₁, h₂⟩ := ih
    obtain ⟨hs, hl⟩ := trial_spec (v := v) (x := x) (M := M) (d := d) (w := w) u z
    have h : a.val ≤ z.val := hs.elim (fun e ↦ (congrArg Label.val e).le) (fun t ↦ t.2.le)
    refine ⟨h.trans h₀, ?_, ?_⟩
    · rcases hs with eq | ⟨e, ha⟩
      · change a = d w ∨ (∃ r, a = extend v x M d w r) ∧ a.val < (d w).val
        rw [show a = z from eq]
        exact h₁
      exact Or.inr ⟨e, ha.trans_le h₀⟩
    intro r hr
    rcases List.mem_cons.mp hr with e | e
    · exact hl r e
    exact h.trans (h₂ r e)

/-- The next distance is at most every candidate and is attained by either the
incumbent or one strictly improving arc. The candidates include all parallel arcs. -/
theorem recurrence (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c)
    (y : X) (k : ℕ) (w : Fin m) :
    let d := bellman v x M y k
    let z := bellman v x M y (k + 1) w
    z.val ≤ (d w).val ∧
      (z = d w ∨ (∃ r, z = extend v x M d w r) ∧ z.val < (d w).val) ∧
      ∀ r, z.val ≤ (extend v x M d w r).val := by
  obtain ⟨hl, he, hr⟩ := relax_spec (v := v) (x := x) (M := M) (w := w)
    (d := bellman v x M y k) (List.finRange m)
  exact ⟨hl, he, fun r ↦ hr r (List.mem_finRange _)⟩

theorem route_cons (r : Fin n) (L : List (Fin n)) :
    route v x M y (r :: L) w = route v x M y L (src M r) + delta v x M r w := by
  rw [route, start, walk, route, add_assoc]

/-- Bounded walk optimality and minimum hops, without assumptions on the old matching. -/
theorem bounded (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c)
    (y : X) (k : ℕ) (w : Fin m) :
    let z := bellman v x M y k w
    z.rows.length ≤ k ∧ z.val = route v x M y z.rows w ∧
      (∀ L : List (Fin n), L.length ≤ k → z.val ≤ route v x M y L w) ∧
      ∀ L : List (Fin n), L.length < z.rows.length → z.val < route v x M y L w := by
  induction k generalizing w with
  | zero =>
    change 0 ≤ 0 ∧ dist y (v w) = route v x M y [] w ∧
      (∀ L : List (Fin n), L.length ≤ 0 → dist y (v w) ≤ route v x M y L w) ∧
      ∀ L : List (Fin n), L.length < 0 → dist y (v w) < route v x M y L w
    simp [route, start, walk]
  | succ k ih =>
    let z := bellman v x M y (k + 1) w
    obtain ⟨hl, he, hr⟩ := recurrence v x M y k w
    obtain ⟨hlen, hval, hmin, hstrict⟩ := ih w
    have low : ∀ L : List (Fin n), L.length ≤ k + 1 → z.val ≤ route v x M y L w := by
      intro L h
      cases L with
      | nil => exact hl.trans (hmin [] (Nat.zero_le _))
      | cons r L =>
        rw [route_cons]
        exact (hr r).trans (add_le_add_left ((ih (src M r)).2.2.1 L
          (Nat.le_of_succ_le_succ h)) _)
    refine ⟨?_, ?_, low, ?_⟩
    · rcases he with e | ⟨⟨r, e⟩, _⟩
      · rw [e]
        exact Nat.le_succ_of_le hlen
      rw [e]
      exact Nat.succ_le_succ (ih (src M r)).1
    · rcases he with e | ⟨⟨r, e⟩, _⟩
      · rw [e]
        exact hval
      rw [e]
      simp only [extend, route_cons, (ih (src M r)).2.1]
    · rcases he with e | ⟨⟨r, e⟩, lt⟩
      · rw [e]
        exact hstrict
      intro L h
      rw [e] at h
      have hle := Nat.succ_le_succ (ih (src M r)).1
      exact lt.trans_le (hmin L (Nat.le_of_lt_succ (lt_of_lt_of_le h hle)))

/-- Budget including matrix construction, initialization and all synchronous rounds. -/
theorem solve_ops (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c)
    (y : X) (k : ℕ) :
    (solve v x M y k).ops = 1 + m * (1 + m * 5 + 1 + n * 32 + 4) +
      (1 + m * 8 + k * (1 + m * (2 + m * 32 + 4) + 2)) := by
  have h : (rounds v x M y (matrix v x M).out k).ops =
      1 + m * 8 + k * (1 + m * (2 + m * 32 + 4) + 2) := by
    induction k with
    | zero => simp [rounds, tab]
    | succ k ih =>
      simp only [rounds, ih, tab, relax, sweep, List.length_finRange, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
  exact congrArg₂ (· + ·) (matrix_ops v x M) h

end OnlineTransportation.WFA.Residual
