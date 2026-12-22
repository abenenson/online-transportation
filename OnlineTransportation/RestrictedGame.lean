module

public import OnlineTransportation.Prices
public import OnlineTransportation.Star

/-!
# Exact games on restricted request sets

Single policies serve all stopping times. Full-word certificates extend by
home requests. Fixed pasts reduce the capacities in the converse direction.
`of_full` and `pad` give these two reductions.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.Game
open Function Finset

variable {m : ℕ} {D : Sites m} {c d : Supply m} {U : Set (Request D)}
  {p : Policy D} {xs : List (Request D)} {a : List (Fin m)} {R : ℝ}

/-- Request set restriction, including the empty prefix. -/
def Allowed (U : Set (Request D)) (xs : List (Request D)) := ∀ x ∈ xs, x ∈ U

/-- Prefix legality and comparison only require admissible requests. -/
def Wins (c : Supply m) (U : Set (Request D)) (p : Policy D) (R : ℝ) :=
  ∀ xs, Allowed U xs → xs.length ≤ c.total →
    c.Fits (run p xs) ∧ ∀ a : List (Fin m), a.length = xs.length → c.Fits a →
      cost xs (run p xs) ≤ R * cost xs a

/-- The free-set restriction on reachable decisions. -/
def Free (c : Supply m) (p : Policy D) :=
  ∀ xs ys, xs.length < c.total → ys.length < c.total →
    c.free (run p xs) = c.free (run p ys) → ∀ x,
      p xs (run p xs) x = p ys (run p ys) x

/-- Exact deterministic value, using the convention that rates are at least one. -/
def Value (c : Supply m) (U : Set (Request D)) (R : ℝ) :=
  IsLeast {r : ℝ | 1 ≤ r ∧ ∃ p, Wins c U p r} R

/-- The rate with only vacancies as memory. -/
def FreeValue (c : Supply m) (U : Set (Request D)) (R : ℝ) :=
  IsLeast {r : ℝ | 1 ≤ r ∧ ∃ p, Free c p ∧ Wins c U p r} R

/-- Supply c with a fixed past removed leaves supply d. -/
def Removes (c : Supply m) (a : List (Fin m)) (d : Supply m) :=
  ∀ i, c.cap i = a.count i + d.cap i

/-- Simulate a given policy with an initial sequence of home requests. -/
def replay (a : List (Fin m)) (p : Policy D) : Policy D :=
  fun xs b x ↦ p (xs ++ a.map D.row) (b ++ a) x

@[simp] theorem allowed_cons {x : Request D} :
    Allowed U (x :: xs) ↔ x ∈ U ∧ Allowed U xs := by simp [Allowed]

@[simp] theorem allowed_nil : Allowed U [] := by simp [Allowed]

theorem nonneg (xs : List (Request D)) (a : List (Fin m)) : 0 ≤ cost xs a := by
  induction xs generalizing a with
  | nil => simp [cost]
  | cons x xs ih =>
    cases a with
    | nil => simp [cost]
    | cons i a => exact add_nonneg (x.nonneg i) (ih _)

theorem rule_free [NeZero m] (r : Rule D) (c : Supply m) : Free c (r.policy c) := by
  intro xs ys _ _ h x
  simp only [Rule.policy,h]

/-- Extend a bound on full words by filling the unassigned comparator slots. -/
theorem of_full (hu : ∀ i, D.row i ∈ U) (hp : Legal c p)
    (h : ∀ xs, Allowed U xs → xs.length = c.total → ∀ a : List (Fin m),
      a.length = xs.length → c.Fits a → cost xs (run p xs) ≤ R * cost xs a) :
    Wins c U p R := by
  intro xs hs hn
  refine ⟨hp xs hn,?_⟩
  intro a hl ha
  induction hd : c.total - xs.length generalizing xs a with
  | zero => exact h xs hs (by omega) a hl ha
  | succ k ih =>
    obtain ⟨i,hi⟩ := Supply.available (a := a) (c := c) (by omega)
    have g := ih (D.row i :: xs) (allowed_cons.mpr ⟨hu i,hs⟩)
      (by simp only [List.length_cons]; omega) (i::a) (by simp [hl]) (ha.cons hi)
      (by simp only [List.length_cons]; omega)
    rw [run,cost,cost,show (D.row i).x i = 0 from D.self i,zero_add] at g
    exact (le_add_of_nonneg_left ((D.row i).nonneg _)).trans g

theorem Removes.size (h : Removes c a d) : c.total = a.length + d.total := by
  rw [← counts a,Supply.total,Supply.total,← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ h i

theorem Removes.fits (h : Removes c a d) (b : List (Fin m)) :
    c.Fits (b ++ a) ↔ d.Fits b := by
  unfold Supply.Fits
  apply forall_congr'
  intro i
  rw [List.count_append,h i]
  omega

theorem Removes.free (h : Removes c a d) (b : List (Fin m)) :
    c.free (b ++ a) = d.free b := by
  ext i
  rw [Supply.mem_free,Supply.mem_free,List.count_append,h i,add_comm]
  omega

private theorem local_cost (D : Sites m) (a : List (Fin m)) : cost (a.map D.row) a = 0 := by
  induction a <;> simp_all [cost,Sites.row,D.self]

private theorem forced (D : Sites m) (a b : List (Fin m)) (l : b.length = a.length)
    (h : cost (a.map D.row) b ≤ 0) : b = a := by
  induction a generalizing b with
  | nil => simpa using l
  | cons i a ih =>
    cases b with
    | nil => simp at l
    | cons j b =>
      change D.d i j + cost (a.map D.row) b ≤ 0 at h
      have e : i = j := by
        by_contra g
        linarith [D.pos i j g,nonneg (a.map D.row) b]
      subst j
      rw [D.self,zero_add] at h
      rw [ih b (by simpa using l) h]

theorem trace (hu : ∀ i, D.row i ∈ U) (hp : Wins c U p R) (h : Removes c a d)
    (xs : List (Request D)) :
    run p (xs ++ a.map D.row) = run (replay a p) xs ++ a := by
  induction xs with
  | nil =>
    have g := (hp (a.map D.row) (by simp [Allowed,hu]) (by simp [h.size])).2 a
      (by simp) ((h.fits []).mpr (by simp [Supply.Fits]))
    rw [local_cost,mul_zero] at g
    exact forced _ _ _ (by simp) g
  | cons x xs ih => rw [List.cons_append,run,ih]; rfl

theorem paid (a : List (Fin m)) (xs : List (Request D)) (b : List (Fin m))
    (l : b.length = xs.length) :
    cost (xs ++ a.map D.row) (b ++ a) = cost xs b := by
  induction xs generalizing b with
  | nil =>
    have e : b = [] := by simpa using l
    simp [e,local_cost,cost]
  | cons x xs ih =>
    cases b with
    | nil => simp at l
    | cons i b => simp [cost,ih b (by simpa using l)]

/-- Removing any amount by home requests preserves every restricted guarantee. -/
theorem pad (hu : ∀ i, D.row i ∈ U) (hp : Wins c U p R) (h : Removes c a d) :
    Wins d U (replay a p) R := by
  intro xs hs hn
  have g := hp (xs ++ a.map D.row)
    (by
      intro x hx
      rcases List.mem_append.mp hx with g|g
      · exact hs x g
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp g
      exact hu _)
    (by rw [List.length_append,List.length_map,h.size]; omega)
  rw [trace hu hp h] at g
  refine ⟨(h.fits _).mp g.1,fun b hl hb ↦ ?_⟩
  have u := g.2 (b ++ a) (by simp [hl]) ((h.fits _).mpr hb)
  rwa [paid a _ _ (run_length _ _),paid a _ _ hl] at u

/-- Simulating a fixed home prefix preserves the vacancy restriction. -/
theorem pad_free (hu : ∀ i, D.row i ∈ U) (hp : Wins c U p R) (h : Removes c a d)
    (hf : Free c p) : Free d (replay a p) := by
  intro xs ys hx hy he x
  have g := hf (xs ++ a.map D.row) (ys ++ a.map D.row)
    (by rw [List.length_append,List.length_map,h.size]; omega)
    (by rw [List.length_append,List.length_map,h.size]; omega)
  rw [trace hu hp h,trace hu hp h,h.free,h.free] at g
  exact g he x

/-- Prices may depend on the final unavailable site, after the run. -/
def Covers (D : Sites m) (R : ℝ) (k i : Fin m) (x : Request D) :=
  ∀ j, x.x i + D.d k i ≤ R * x.x j + D.d k j

/-- A rowwise certificate for a fixed last site. -/
def Rows (D : Sites m) (R : ℝ) (k : Fin m) : List (Request D) → List (Fin m) → Prop
  | [], [] => True
  | x :: xs, i :: a => Covers D R k i x ∧ Rows D R k xs a
  | _, _ => False

theorem last_covers (h : 1 ≤ R) (k : Fin m) (x : Request D) :
    Covers D R k k x := by
  intro j
  rw [D.self,add_zero]
  linarith [x.upper k j,D.symm k j,mul_le_mul_of_nonneg_right h (x.nonneg j)]

private theorem sum_rows {k : Fin m} (h : Rows D R k xs a)
    (b : List (Fin m)) (hl : b.length = xs.length) :
    cost xs a + bill (D.d k) a ≤ R * cost xs b + bill (D.d k) b := by
  induction xs generalizing a b with
  | nil =>
    cases a <;> cases b <;> simp_all [Rows,cost]
  | cons x xs ih =>
    cases a with
    | nil => exact False.elim h
    | cons i a =>
      cases b with
      | nil => simp at hl
      | cons j b =>
        rw [Rows] at h
        rw [cost,cost,Exhaustion.bill_cons,Exhaustion.bill_cons]
        linarith only [h.1 j,ih h.2 b (by simpa using hl)]

theorem cancel {k : Fin m} {b : List (Fin m)} (h : Rows D R k xs a)
    (ha : c.Fits a) (hb : c.Fits b) (hl : a.length = c.total)
    (hs : b.length = xs.length) (hn : xs.length = c.total) :
    cost xs a ≤ R * cost xs b := by
  have e : bill (D.d k) a = bill (D.d k) b :=
    sum_congr rfl fun i _ ↦ by rw [ha.full hl,hb.full (hs.trans hn)]
  linarith only [sum_rows h b hs,e]

end OnlineTransportation.Game
