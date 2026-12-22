module

public import OnlineTransportation.FivePoints

/-!
# A causal endpoint decision

The history rule compares vote totals, resolving equality by the current vote
and finally to the right. The vacancy rule uses just the current vote.
`majority` and `critical` handle both orientations and exact ties.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.Game.Five
open Function Finset

variable {k : ℕ} {x y : Request D} {xs : List (Request D)}
  {i j l : Fin 3} {a : List (Fin 3)} {R : ℝ} {p : Policy D}

/-- Target of the history or vacancy defense. -/
def rate (history : Bool) (k : ℕ) : ℝ :=
  if history then (if k = 1 then 3 else 7/2) else 13/3

/-- Compare total votes first when history is enabled. -/
def choose (history : Bool) (xs : List (Request D)) (y : Request D) : Fin 3 :=
  let u := if history then votes 1 (y :: xs) else 0
  let w := if history then votes 2 (y :: xs) else 0
  if w < u ∨ (u = w ∧ vote 2 y < vote 1 y) then 1 else 2

/-- Extra price for a compulsory assignment to the other endpoint. -/
def extra (l : Fin 3) (xs : List (Request D)) : ℝ := if votes l xs = 0 then 4 else 2

variable {history : Bool}

theorem rate_ge (history : Bool) (k) : 3 ≤ rate history k := by
  unfold rate
  split_ifs <;> norm_num

theorem chosen (history : Bool) (xs) (y) : choose history xs y ≠ 0 := by
  unfold choose
  dsimp only
  split_ifs <;> decide

/-- Both signs and ties, with no prior assumption about which endpoint wins. -/
theorem majority (e : i = choose true xs y) (hl : l ≠ 0) (ne : i ≠ l) :
    votes l (y::xs) ≤ votes i (y::xs) ∧
      (votes l (y::xs) = votes i (y::xs) → vote l y ≤ vote i y) := by
  have hi : i ≠ 0 := e ▸ chosen true xs y
  rcases reflect hi hl ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [choose,ite_true] at e <;> split at e <;> first | contradiction | grind

private theorem unit_vote (e : i = choose true xs y) (hl : l ≠ 0) (ne : i ≠ l)
    (h : 1 ≤ votes l (y::xs)) (hn : xs.length = 1)
    (hu : ∀ z ∈ y::xs, Interior z) : 1 ≤ vote i y := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hn
  have hi : i ≠ 0 := e ▸ chosen true _ _
  obtain ⟨g,u⟩ := majority e hl ne
  have d : votes i [x] + votes l [x] ≤ 1 := by
    rw [split_mass (fun z hz ↦ hu z (List.mem_cons_of_mem _ hz)) hi hl ne]
    have hx := hu x (by simp)
    rcases hx with rfl|rfl|rfl <;> norm_num [mass,row,point,arrival,sites,coord,Real.dist_eq]
  by_contra! bad
  have z : vote i y = 0 := by
    unfold vote at *
    split <;> grind
  rw [votes,show votes i [y,x] = vote i y + votes i [x] from rfl,z] at g u
  rw [votes] at h
  have w := votes_pos l [x]
  have q : vote l y + votes l [x] = 0 + votes i [x] := by linarith
  linarith [u q]

/-- This is the difficult case, when the last comparator takes the chosen endpoint. -/
theorem critical (e : i = choose history xs y) (hl : l ≠ 0) (ne : i ≠ l)
    (hn : xs.length = k) (hu : ∀ z ∈ y::xs, Interior z) :
    mass (y::xs) + 12 - 2 * vote i y ≤
      rate history k * (mass (y::xs) + extra l (y::xs)) := by
  have hi : i ≠ 0 := e ▸ chosen history _ _
  have d := split_mass hu hi hl ne
  have v := vote_pos i y
  have m := mass_pos (y::xs)
  rcases vote_gap l (y::xs) with h|h
  · rw [extra,ite_eq_left h]
    linarith [mul_le_mul_of_nonneg_right (rate_ge history k)
      (by linarith : 0 ≤ mass (y::xs)+4)]
  rw [extra,ite_eq_right (show votes l (y::xs) ≠ 0 by linarith)]
  cases history with
  | false =>
    rw [show rate false k = 13/3 by simp [rate]]
    linarith [votes_pos i (y::xs)]
  | true =>
    have g := (majority e hl ne).1
    by_cases hk : k = 1
    · rw [show rate true k = 3 by simp [rate,hk]]
      linarith [unit_vote e hl ne h (hn.trans hk) hu]
    rw [show rate true k = 7/2 by simp [rate,hk]]
    linarith

end OnlineTransportation.Game.Five
