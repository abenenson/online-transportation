module

public import OnlineTransportation.UltraCrossing

/-!
# Sharp support factor in an ambient ultrametric

Combine the finitely many threshold inequalities and realize equality with
a hub and leaves in an equidistant cluster, surrounded by an outer shell.
`ultra` gives the upper bound and `ultra_sharp` realizes it at every active set.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Ultrametric
open Function Finset

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
  {c : Supply m} {v : Fin m → X} {x : Fin n → X}
  {a b : Fin n → Slot c} {p : Policy X c} {γ : ℝ}

private theorem levels (S : Finset ℝ) (h : ∀ d ∈ S, 0 < d) :
    ∃ w : ℝ → ℝ, (∀ d ∈ S, 0 ≤ w d) ∧
      ∀ y ∈ S, (∑ d ∈ S, w d * (if d ≤ y then 1 else 0)) = y := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨0,by simp⟩
  | insert d S hd ih =>
    obtain ⟨w,hw,he⟩ := ih (fun y hy ↦ h y (mem_insert_of_mem hy))
    have ne : d ∉ S := fun g ↦ (hd d g).false
    have l : (∑ y ∈ S, w y) ≤ d := by
      rcases S.eq_empty_or_nonempty with rfl|g
      · simpa using (h d (mem_insert_self _ _)).le
      have u := he _ (max'_mem S g)
      have e : (∑ y ∈ S, w y) = S.max' g := by
        refine Eq.trans ?_ u
        exact sum_congr rfl fun y hy ↦ by rw [ite_eq_left (le_max' _ _ hy),mul_one]
      rw [e]
      exact (hd _ (max'_mem S g)).le
    let f := fun x ↦ if x = d then d - ∑ y ∈ S, w y else w x
    have g (y) (hy : y ∈ S) : f y = w y := ite_eq_right (hd y hy).ne
    refine ⟨f,?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · simpa [f] using sub_nonneg.mpr l
      rw [g y hy]
      exact hw _ hy
    intro y hy
    rw [sum_insert ne]
    rcases mem_insert.mp hy with rfl|hy
    · rw [ite_eq_left le_rfl,mul_one,show f y = y - ∑ z ∈ S, w z from ite_eq_left rfl]
      suffices (∑ z ∈ S, f z * (if z ≤ y then 1 else 0)) = ∑ z ∈ S, w z by
        rw [this,sub_add_cancel]
      exact sum_congr rfl fun z hz ↦ by rw [g z hz,ite_eq_left (hd z hz).le,mul_one]
    rw [ite_eq_right (hd y hy).not_ge,mul_zero,zero_add]
    exact (sum_congr rfl (fun z hz ↦ by rw [g z hz])).trans (he _ hy)

private theorem combine (f g : Fin n → ℝ) (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (s : ℝ) (h : ∀ d : ℝ, 0 < d →
      (∑ r, if d ≤ f r then (1:ℝ) else 0) ≤ s * ∑ r, if d ≤ g r then (1:ℝ) else 0) :
    ∑ r, f r ≤ s * ∑ r, g r := by
  let S := (univ.image f ∪ univ.image g).filter fun d ↦ 0 < d
  obtain ⟨w,hw,he⟩ := levels S (fun _ h ↦ (mem_filter.mp h).2)
  have eq (u : Fin n → ℝ) (hu : ∀ r, 0 ≤ u r)
      (hs : ∀ r, u r ∈ univ.image f ∪ univ.image g) :
      (∑ d ∈ S, w d * ∑ r, if d ≤ u r then (1:ℝ) else 0) = ∑ r, u r := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rcases (hu r).eq_or_lt with g|g
    · rw [← g]
      exact sum_eq_zero fun d hd ↦ by rw [ite_eq_right (mem_filter.mp hd).2.not_ge,mul_zero]
    exact he _ (mem_filter.mpr ⟨hs r,g⟩)
  rw [← eq f hf (fun r ↦ mem_union_left _ (mem_image_of_mem _ (mem_univ _))),
    ← eq g hg (fun r ↦ mem_union_right _ (mem_image_of_mem _ (mem_univ _))), mul_sum]
  apply sum_le_sum
  intro d hd
  rw [mul_left_comm s]
  exact mul_le_mul_of_nonneg_left (h d (mem_filter.mp hd).2) (hw d hd)

/-- Sharp factor for every comparison and every minimizing tie. -/
theorem ultra (hg : 0 ≤ γ) (hp : Minimizes γ v p)
    (hn : n ≤ c.total) (ha : Injective a) :
    cost v x (run p x) ≤ (support a).card * cost v x a := by
  obtain ⟨he,ho⟩ := greedy hg hp (x := x) hn
  exact combine _ _ (fun _ ↦ dist_nonneg) (fun _ ↦ dist_nonneg) _
    (fun _ hd ↦ crossing (hp.legal x hn) ha he ho hd)

open Active Active.Point
variable {J : Finset (Fin m)}

/-- Radius of the smallest shell enclosing a point. -/
def radius : Shell J → ℝ
  | hub => 1
  | leaf j => if j ∈ J then 1 else J.card + 2

theorem radius_pos (x : Shell J) : 0 < radius x := by
  cases x with
  | hub => exact zero_lt_one
  | leaf j => rw [radius]; split <;> positivity

/-- Distinct points meet at the greater radius. -/
def shellDist (x y : Shell J) := if x = y then 0 else max (radius x) (radius y)

theorem shell_nonneg (x y : Shell J) : 0 ≤ shellDist x y := by
  unfold shellDist
  split
  · exact le_rfl
  exact (radius_pos x).le.trans (le_max_left _ _)

theorem shell_tri (x y z : Shell J) :
    shellDist x z ≤ max (shellDist x y) (shellDist y z) := by
  by_cases h : x = y
  · subst x; exact le_max_right _ _
  by_cases g : y = z
  · subst z; exact le_max_left _ _
  by_cases e : x = z
  · rw [shellDist,ite_eq_left e]
    exact (shell_nonneg x y).trans (le_max_left _ _)
  rw [shellDist,shellDist,shellDist,ite_eq_right e,ite_eq_right h,ite_eq_right g]
  exact max_le_max (le_max_left _ _) (le_max_right _ _)

instance : MetricSpace (Shell J) where
  dist := shellDist
  dist_self x := by simp [shellDist]
  dist_comm x y := by simp [shellDist,eq_comm,max_comm]
  dist_triangle x y z := (shell_tri x y z).trans (max_le
    (le_add_of_nonneg_right (shell_nonneg _ _)) (le_add_of_nonneg_left (shell_nonneg _ _)))
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra g
    rw [shellDist,ite_eq_right g] at h
    exact (radius_pos x).not_ge ((le_max_left _ _).trans_eq h)

instance : IsUltrametricDist (Shell J) := ⟨shell_tri⟩

theorem shell_chase (J : Finset (Fin m)) :
    Chase leaf hub (fun y : Shell J ↦ fun j ↦ dist y (leaf j)) J 1 := by
  change Chase leaf hub (fun y : Shell J ↦ fun j ↦ shellDist y (leaf j)) J 1
  refine ⟨fun _ _ ↦ shell_nonneg _ _,fun _ ↦ by simp [shellDist],?_,?_,?_,?_⟩
  · intro i j h
    exact leaf.inj (dist_eq_zero.mp (show dist (leaf i : Shell J) (leaf j) = 0 from h))
  · intro j hj
    simp [shellDist,radius,hj]
  · intro j hj k hk e
    simp [shellDist,radius,hj,hk,e]
  intro k hk
  have h : (1:ℝ) < J.card + 2 := by linarith [(Nat.cast_nonneg (α := ℝ) J.card)]
  have e : rate J 1 ≤ J.card + 2 := by unfold rate; linarith
  refine ⟨?_,?_,?_⟩
  · simpa [shellDist,radius,hk,max_eq_right h.le] using h
  · simpa [shellDist,radius,hk,max_eq_right h.le] using e
  intro j hj
  have g : j ≠ k := fun g ↦ hk (g ▸ hj)
  simpa [shellDist,radius,hk,hj,g,max_eq_right h.le] using And.intro h e

/-- Every supply and nonempty active set, including a singleton. -/
theorem ultra_sharp (c : Supply m) (J : Finset (Fin m)) (hj : J.Nonempty)
    (p : Policy (Shell J) c) (hg : 0 ≤ γ) (hp : Minimizes γ leaf p) :
    Witness leaf hub (fun y j ↦ dist y (leaf j)) J p J.card := by
  have l := Active.lower (shell_chase J) hj hp.legal
  rw [show rate J 1 = J.card by unfold rate; ring] at l
  apply exact_of_upper l
  intro n x a hn ha
  have u := ultra hg hp (x := x) hn ha.1
  constructor
  · intro h
    change cost leaf x a = 0 at h
    rw [h,mul_zero] at u
    exact u.antisymm cost_nonneg
  intro hs
  rw [hs] at u
  exact u

end OnlineTransportation.WFA.Ultrametric
