module

public import OnlineTransportation.SupportChase
public import OnlineTransportation.Directed
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Prescribed-support sharpness

A directed star specializes to the ordinary star at unit reversal. The same
active set in an ultrametric shell realizes a different chase rate.
`star` and `directed_exact` give equality. `fee_lower` rules out a smaller global bound.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Active
open Function Finset

open Priced
variable {m : ℕ} {α : ℝ} {c : Supply m} {J : Finset (Fin m)}

/-- Hub, active leaves and distant inactive leaves. -/
inductive Point (J : Finset (Fin m)) (shell : Bool)
  | hub
  | leaf (i : Fin m)
  deriving DecidableEq

open Point

/-- Ordinary or directed star points. -/
abbrev Radial (J : Finset (Fin m)) := Point J false

/-- Ultrametric star points. -/
abbrev Shell (J : Finset (Fin m)) := Point J true

/-- Unit selected arms, with a long outer layer. -/
def arm {s : Bool} (α : ℝ) : Point J s → ℝ
  | hub => 0
  | leaf j => if j ∈ J then 1 else 2 + J.card * (1+α)

/-- Into the hub at price α, out of it at price one. -/
def arc (α : ℝ) (x y : Radial J) :=
  if x = y then 0 else α * arm α x + arm α y

private theorem arm_leaf {s : Bool} (hα : 1 ≤ α) (i : Fin m) :
    0 < arm α (leaf i : Point J s) := by
  have : 0 < α := lt_of_lt_of_le zero_lt_one hα
  rw [arm]
  split
  · exact zero_lt_one
  exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by linarith))

private theorem arm_pos {s : Bool} (hα : 1 ≤ α) (x : Point J s) : 0 ≤ arm α x := by
  cases x with
  | hub => exact le_rfl
  | leaf i => exact (arm_leaf hα i).le

private theorem apart {s : Bool} {x y : Point J s} (hα : 1 ≤ α) (h : x ≠ y) :
    0 < arm α x ∨ 0 < arm α y := by
  cases x <;> cases y
  · exact (h rfl).elim
  · exact Or.inr (arm_leaf hα _)
  all_goals exact Or.inl (arm_leaf hα _)

/-- A directed star metric on the entire request space. -/
def starMetric (J : Finset (Fin m)) (hα : 1 ≤ α) : Directed (Radial J) α where
  cost := arc α
  one := hα
  pos x y := by
    unfold arc
    split
    · exact le_rfl
    exact add_nonneg (mul_nonneg (zero_le_one.trans hα) (arm_pos hα x)) (arm_pos hα y)
  self x := by simp [arc]
  sep x y h := by
    rw [arc,ite_eq_right h]
    rcases apart hα h with e|e
    · exact add_pos_of_pos_of_nonneg (mul_pos (zero_lt_one.trans_le hα) e) (arm_pos hα y)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (zero_le_one.trans hα) (arm_pos hα x)) e
  tri x y z := by
    by_cases h : x = y
    · simp [h,arc]
    by_cases g : y = z
    · simp [g,arc]
    unfold arc
    rw [ite_eq_right h,ite_eq_right g]
    split <;> linarith [arm_pos hα y,arm_pos hα z,
      mul_nonneg (zero_le_one.trans hα) (arm_pos hα x),
      mul_nonneg (zero_le_one.trans hα) (arm_pos hα y)]
  rev x y := by
    by_cases h : x = y
    · simp [h,arc]
    rw [arc,arc,ite_eq_right h,ite_eq_right (Ne.symm h)]
    have u := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hα hα) (arm_pos hα y)
    linarith

instance : MetricSpace (Radial J) where
  dist := arc 1
  dist_self := (starMetric J le_rfl).self
  dist_comm x y := by simp [arc,eq_comm,add_comm]
  dist_triangle := (starMetric J le_rfl).tri
  eq_of_dist_eq_zero := fun {x y} h ↦ by
    by_contra e
    exact ((starMetric J le_rfl).sep x y e).ne h.symm

theorem directed_chase (J : Finset (Fin m)) (hα : 1 ≤ α) :
    Chase leaf hub (fun y j ↦ arc (J := J) α y (leaf j)) J (1+α) := by
  let d := starMetric J hα
  refine ⟨fun x j ↦ d.pos x (leaf j),fun j ↦ d.self _,?_,?_,?_,?_⟩
  · intro j k e
    by_contra g
    exact (d.sep (leaf j) (leaf k) (by simp [g])).ne e.symm
  · intro j hj
    simp [arc,arm,hj]
  · intro j hj k hk e
    simp [arc,e,arm,hj,hk,add_comm]
  intro k hk
  have u : 0 ≤ (J.card:ℝ) * (1+α) := mul_nonneg (by positivity) (by linarith)
  simp only [arc,arm,rate,ite_false,reduceCtorEq,mul_zero,zero_add,hk]
  refine ⟨by linarith,by linarith,?_⟩
  intro j hj
  have e : j ≠ k := fun e ↦ hk (e ▸ hj)
  simp [e,hj]
  constructor <;> linarith

/-- Directed sharpness at every active support, including a separate preload failure. -/
theorem sharp_directed (c : Supply m) (J : Finset (Fin m)) (hj : J.Nonempty)
    (hα : 1 ≤ α) (p : Policy (Radial J) c) (hp : Legal p) :
    let d := starMetric J hα
    Broken leaf J (fun y j ↦ d.cost y (leaf j)) p ∨
      ∃ R ≥ 1 + ((J.card:ℝ)-1)*(1+α),
        Witness leaf hub (fun y j ↦ d.cost y (leaf j)) J p R :=
  lower (directed_chase J hα) hj hp

/-- Any deterministic rule on the ordinary star. -/
theorem star_lower (c : Supply m) (J : Finset (Fin m)) (hj : J.Nonempty)
    (p : Policy (Radial J) c) (hp : Legal p) :
    Broken leaf J (fun y j ↦ dist y (leaf j)) p ∨
      ∃ R ≥ 2 * (J.card : ℝ) - 1, Witness leaf hub (fun y j ↦ dist y (leaf j)) J p R := by
  rw [show 2 * (J.card : ℝ) - 1 = rate J (1+1) by unfold rate; ring]
  exact lower (directed_chase J le_rfl) hj hp

theorem exact_of_upper {X : Type*} {v : Fin m → X} {o : X} {h : X → Fin m → ℝ}
    {p : Policy X c} {B : ℝ}
    (hl : Broken v J h p ∨ ∃ R ≥ B, Witness v o h J p R)
    (hu : ∀ {n} (x : Fin n → X) (a : Fin n → Slot c), n ≤ c.total → Shape h x a →
      (pay h x a = 0 → pay h x (run p x) = 0) ∧
      (support a = J → pay h x (run p x) ≤ B * pay h x a)) :
    Witness v o h J p B := by
  rcases hl with ⟨_,x,a,hn,ha,e,g,_⟩ | ⟨R,hR,n,x,hn,ht,hx,⟨a,ha⟩,u,g⟩
  · exact (g.ne ((hu x a hn ha).1 e).symm).elim
  obtain ⟨e,hs⟩ := u a ha
  have l := (hu x a ht ha).2 hs
  rw [e,mul_one] at l
  exact ⟨n,x,hn,ht,hx,⟨a,ha⟩,u,le_antisymm l (hR.trans g.ge)⟩

/-- Matching at coefficient one attains the support coefficient exactly. -/
theorem star (c : Supply m) (J : Finset (Fin m)) (hj : J.Nonempty)
    (p : Policy (Radial J) c) (hp : Minimizes 1 leaf p) :
    Witness leaf hub (fun y j ↦ dist y (leaf j)) J p (2 * J.card - 1) := by
  apply exact_of_upper (star_lower c J hj p hp.legal)
  intro n x a hn ha
  refine ⟨fun e ↦ zero_cost hp hn ha (Or.inl e),fun hs ↦ ?_⟩
  have e := support_bound hp hn (show Optimal leaf x a from ha)
  rw [hs] at e
  exact e

/-- Unpriced directed matching attains every support rate. -/
theorem directed_exact (c : Supply m) (J : Finset (Fin m)) (hj : J.Nonempty)
    (hα : 1 ≤ α) (p : Policy (Radial J) c)
    (hp : Priced.Rule (arcs (starMetric J hα) leaf (freeCopies c)) Priced.all p) :
    Witness leaf hub (fun y j ↦ arc α y (leaf j)) J p (1+((J.card:ℝ)-1)*(1+α)) := by
  let T := arcs (starMetric J hα) leaf (freeCopies c)
  apply exact_of_upper (sharp_directed c J hj hα p hp.legal)
  intro n x a hn ha
  have eq (b : Fin n → Slot c) :
      bill T x b = pay (fun y j ↦ (starMetric J hα).cost y (leaf j)) x b :=
    free_bill T (fun _ ↦ rfl)
  have h : BilledOptimal T x a := by
    refine ⟨ha.1,fun b hb ↦ ?_⟩
    rw [eq,eq]
    exact ha.2 b hb
  have u := convex T hp hn h
  rw [eq,eq,show T.α = α from rfl,add_comm α] at u
  constructor
  · intro e
    rw [e,mul_zero] at u
    exact u.antisymm (pay_nonneg fun _ _ ↦ (starMetric J hα).pos _ _)
  intro hs
  rw [hs] at u
  exact u

/-- Even with opening fees allowed, no smaller global factor works.
The sharp subfamily has zero fees and zero marginal charges. -/
theorem fee_lower [NeZero m] (c : Supply m) (hα : 1 ≤ α) (R : ℝ)
    (hR : R < 1 + ((m:ℝ)-1)*(1+α)) (p : Policy (Radial (univ : Finset (Fin m))) c)
    (hp : Legal p) :
    let T := arcs (starMetric univ hα) leaf (freeCopies c)
    ∃ (n : ℕ) (x : Fin n → Radial (univ : Finset (Fin m))) (a : Fin n → Slot c),
      n ≤ c.total ∧ Injective a ∧ R * totalBill T (freeSites m) x a <
        totalBill T (freeSites m) x (run p x) := by
  let J := (univ : Finset (Fin m))
  let T := arcs (starMetric J hα) leaf (freeCopies c)
  have eq {n} (x : Fin n → Radial J) (a : Fin n → Slot c) :
      totalBill T (freeSites m) x a = pay (fun y j ↦ arc α y (leaf j)) x a :=
    (free_total T).trans (free_bill T (fun _ ↦ rfl))
  rcases lower (directed_chase J hα) univ_nonempty hp with
    ⟨n,x,a,hn,ha,e,u,_⟩ | ⟨r,hr,n,x,_,hn,_,⟨a,ha⟩,h,u⟩
  · refine ⟨n,x,a,hn,ha.1,?_⟩
    rw [eq,eq,e,mul_zero]
    exact u
  refine ⟨n,x,a,hn,ha.1,?_⟩
  rw [eq,eq,(h a ha).1,mul_one,u]
  exact hR.trans_le (by simpa [rate,J] using hr)

end OnlineTransportation.WFA.Active
