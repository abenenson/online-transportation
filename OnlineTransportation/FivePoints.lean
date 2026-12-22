module

public import OnlineTransportation.TwoValue
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Five requests on a three-site line

The center is site zero. Sites one and two are the left and right endpoints.
Capacity k at the center is positive in all game results.
`classify` lists the profiles and `split_mass` relates their votes to cost.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.Game.Five
open Function Finset

/-- Coordinates of center, left endpoint and right endpoint. -/
def coord (i : Fin 3) : ℝ := if i = 0 then 0 else if i = 1 then -4 else 4

/-- The three sites are distinct. -/
def sites : Fin 3 ↪ ℝ :=
  ⟨coord,by intro i j; fin_cases i <;> fin_cases j <;> norm_num [coord]⟩

/-- The line restricted to the three sites. -/
def D := ambient sites

/-- Distance profile from a real coordinate. -/
def point (t : ℝ) : Request D := arrival sites t

/-- Exactly five admissible request coordinates. -/
def fivePoints : Set (Request D) := point '' {(-4:ℝ),-1,0,1,4}

/-- Interior means one of the three middle points. -/
def Interior (x : Request D) := x = D.row 0 ∨ x = point (-1) ∨ x = point 1

/-- Positive central supply, with a harmless default for the unused k = 0 input. -/
def supply (k : ℕ) : Supply 3 where
  cap i := if i = 0 then max 1 k else 1
  pos i := by split <;> omega

variable {k : ℕ} {x y : Request D} {xs : List (Request D)}
  {i j l : Fin 3} {a : List (Fin 3)} {R : ℝ} {p : Policy D}

theorem cap (hk : 0 < k) (i : Fin 3) : (supply k).cap i = if i = 0 then k else 1 := by
  simp [supply,max_eq_right (show 1 ≤ k from hk)]

theorem total (hk : 0 < k) : (supply k).total = k+2 := by
  simp [Supply.total,Fin.sum_univ_succ,cap hk]

theorem counts3 (a : List (Fin 3)) : a.length = a.count 0 + a.count 1 + a.count 2 := by
  have h := counts a
  simp [Fin.sum_univ_succ] at h
  omega

theorem endpoints (hi : i ≠ 0) : i = 1 ∨ i = 2 := by omega

theorem reflect (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j) :
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by omega

theorem center (hi : i ≠ 0) : D.d 0 i = 4 := by
  rcases endpoints hi with rfl | rfl <;> norm_num [D,ambient,sites,coord,Real.dist_eq]

theorem apart (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j) : D.d i j = 8 := by
  rcases reflect hi hj ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [D,ambient,sites,coord,Real.dist_eq]

theorem row (i) : D.row i = point (coord i) := rfl

theorem homes (i) : D.row i ∈ fivePoints := by
  rw [row]
  apply Set.mem_image_of_mem
  fin_cases i <;> simp [coord]

theorem left : point (-1) ∈ fivePoints := Set.mem_image_of_mem _ (by simp)

theorem right : point 1 ∈ fivePoints := Set.mem_image_of_mem _ (by simp)

theorem classify (hx : x ∈ fivePoints) :
    Interior x ∨ ∃ j ≠ 0, x = D.row j := by
  obtain ⟨t,ht,rfl⟩ := hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact Or.inr ⟨1,by decide,rfl⟩
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (Or.inr rfl))
  exact Or.inr ⟨2,by decide,rfl⟩

/-- One vote for the endpoint approached to within three. -/
def vote (j : Fin 3) (x : Request D) : ℝ := if x.x j = 3 then 1 else 0

/-- Requests at unit distance on a given side. -/
def votes (j : Fin 3) : List (Request D) → ℝ
  | [] => 0
  | y :: ys => vote j y + votes j ys

/-- Total distance to the center. -/
def mass : List (Request D) → ℝ
  | [] => 0
  | y :: ys => y.x 0 + mass ys

theorem vote_pos (j) (x) : 0 ≤ vote j x := by unfold vote; split <;> norm_num

theorem votes_pos (j) (xs) : 0 ≤ votes j xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (vote_pos _ _) ih

theorem mass_pos (xs) : 0 ≤ mass xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (x.nonneg _) ih

theorem detail (hx : Interior x) (hi : i ≠ 0) :
    x.x i = x.x 0 + 4 - 2 * vote i x ∧ x.x 0 < x.x i ∧ 3 ≤ x.x i := by
  rcases hx with rfl|rfl|rfl <;> rcases endpoints hi with rfl|rfl <;>
    norm_num [vote,row,point,arrival,sites,coord,Real.dist_eq]

theorem both (hx : Interior x) : vote 1 x + vote 2 x = x.x 0 := by
  rcases hx with rfl|rfl|rfl <;> norm_num [vote,row,point,arrival,sites,coord,Real.dist_eq]

theorem split_mass (h : ∀ x ∈ xs, Interior x) (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j) :
    votes i xs + votes j xs = mass xs := by
  induction xs with
  | nil => simp [votes,mass]
  | cons x xs ih =>
    rw [votes,votes,mass]
    have g := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have l := both (h x (by simp))
    rcases reflect hi hj ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith

theorem vote_gap (j) (xs) : votes j xs = 0 ∨ 1 ≤ votes j xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rw [votes,vote]
    split
    · exact Or.inr (le_add_of_nonneg_right (votes_pos _ _))
    rwa [zero_add]

end OnlineTransportation.Game.Five
