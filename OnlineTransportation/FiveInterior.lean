module

public import OnlineTransportation.FiveChoice

/-!
# Full-word bounds when the center fills before either endpoint

Fix the comparator's last site. Each earlier assignment contributes its
center distance and an extra charge if it uses an endpoint.
`special` treats every choice of final comparator site.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.Game.Five
open Function Finset

variable {k : ℕ} {x y : Request D} {xs : List (Request D)}
  {i j l : Fin 3} {a : List (Fin 3)} {R : ℝ} {p : Policy D}
  {history : Bool}

private def price (l : Fin 3) (L : ℝ) (j : Fin 3) :=
  if j = 0 then 0 else if j = l then L else 2

private theorem floor_cost (hu : ∀ z ∈ xs, Interior z) (hn : a.length = xs.length)
    (l : Fin 3) (L : ℝ) (hL : L = 2 ∨ (L = 4 ∧ votes l xs = 0)) :
    mass xs + bill (price l L) a ≤ cost xs a := by
  induction xs generalizing a with
  | nil => simp [mass,bill,cost,show a = [] by simpa using hn]
  | cons x xs ih =>
    cases a with
    | nil => simp at hn
    | cons i a =>
      have h := hu x (by simp)
      have step : x.x 0 + price l L i ≤ x.x i := by
        by_cases hi : i = 0
        · simp [hi,price]
        have d := (detail h hi).1
        have v : vote i x ≤ 1 := by unfold vote; split <;> norm_num
        rw [price,ite_eq_right hi]
        split
        next e =>
          subst i
          rcases hL with rfl|⟨rfl,g⟩
          · linarith
          rw [votes] at g
          linarith [votes_pos l xs]
        linarith
      have next : L = 2 ∨ (L = 4 ∧ votes l xs = 0) := by
        rcases hL with e|⟨e,g⟩
        · exact Or.inl e
        rw [votes] at g
        exact Or.inr ⟨e,by linarith [vote_pos l x,votes_pos l xs]⟩
      have u := ih (fun z hz ↦ hu z (List.mem_cons_of_mem _ hz))
        (by simpa using hn : a.length = xs.length) next
      rw [mass,Exhaustion.bill_cons,cost]
      linarith

private theorem comparison (hk : 0 < k) (hl : l ≠ 0) (hn : xs.length = k+1)
    (hu : ∀ z ∈ xs, Interior z) (ha : (supply k).Fits (j::a)) (he : a.length = xs.length) :
    mass xs + 2 + extra l xs ≤ cost xs a + price l (extra l xs) j := by
  let L := extra l xs
  have h : L = 2 ∨ (L = 4 ∧ votes l xs = 0) := by unfold L extra; split <;> simp_all
  have u := floor_cost hu he l L h
  have g := ha.full (by rw [List.length_cons,he,hn,total hk])
  have e : bill (price l L) (j::a) = 2 + L := by
    rcases endpoints hl with rfl | rfl <;>
      simp [bill,g,price,cap hk,Fin.sum_univ_succ,add_comm]
  rw [Exhaustion.bill_cons] at e
  change mass xs + 2 + L ≤ cost xs a + price l L j
  linarith only [e,u]

/-- Compare the last row at its true coordinate, with all three possible
comparator destinations. -/
theorem special (hk : 0 < k) (hn : xs.length = k) (hu : ∀ z ∈ y::xs, Interior z)
    (e : i = choose history xs y) (hl : l ≠ 0) (ne : i ≠ l) (z : Request D)
    (ha : (supply k).Fits (j::a)) (he : a.length = (y::xs).length) :
    z.x l + (y.x i + mass xs) ≤ rate history k * cost (z::y::xs) (j::a) := by
  have hi : i ≠ 0 := e ▸ chosen history _ _
  have f := comparison hk hl (by simp [hn] : (y::xs).length = k+1) hu ha he
  have d := (detail (hu y (by simp)) hi).1
  have g : y.x i + mass xs = mass (y::xs) + 4 - 2 * vote i y := by
    rw [mass,d]; ring
  have v := vote_pos i y
  have m := mass_pos (y::xs)
  have r := rate_ge history k
  have u : 1 ≤ rate history k := by linarith
  have lz := mul_le_mul_of_nonneg_right u (z.nonneg j)
  have xz := z.upper l j
  have w := mul_le_mul_of_nonneg_right r (nonneg (y::xs) a)
  rw [cost,g]
  by_cases h : j = i
  · subst j
    rw [price,ite_eq_right hi,ite_eq_right ne] at f
    rw [apart hi hl ne] at xz
    have ub : mass (y::xs) + extra l (y::xs) ≤ cost (y::xs) a := by linarith
    linarith only [critical e hl ne hn hu,lz,xz,
      mul_le_mul_of_nonneg_left ub (by linarith : 0 ≤ rate history k)]
  by_cases hj : j = 0
  · subst j
    rw [center hl] at xz
    rw [price,ite_eq_left rfl] at f
    have q : 2 ≤ extra l (y::xs) := by unfold extra; split <;> norm_num
    linarith only [q,f,m,v,lz,xz,w]
  have h' : j = l := by omega
  subst j
  rw [price,ite_eq_right hl,ite_eq_left rfl] at f
  linarith

end OnlineTransportation.Game.Five
