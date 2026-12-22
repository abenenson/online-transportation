module

public import OnlineTransportation.SharpStar

/-!
# Prescribed fees and varying metric scale

`prescribed` defeats each smaller factor by choosing a scale before the policy.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Active
open Function Finset

open Priced Point
variable {m n : ℕ} {α t : ℝ} {c : Supply m}

/-- The ordinary directed star on all m leaves. -/
abbrev FullStar (m : ℕ) := Radial (univ : Finset (Fin m))

/-- Rescaling preserves directed triangle and reversal. -/
def dilate (m : ℕ) (hα : 1 ≤ α) (ht : 0 < t) : Directed (FullStar m) α where
  cost x y := t * arc α x y
  one := hα
  pos x y := mul_nonneg ht.le ((starMetric univ hα).pos x y)
  self x := by simp [arc]
  sep x y h := mul_pos ht ((starMetric univ hα).sep x y h)
  tri x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((starMetric univ hα).tri x y z) ht.le
  rev x y := by
    rw [mul_left_comm α]
    exact mul_le_mul_of_nonneg_left ((starMetric univ hα).rev x y) ht.le

private theorem formula (f : Fees m) (hα : 1 ≤ α) (ht : 0 < t)
    (x : Fin n → FullStar m) (a : Fin n → Slot c) :
    totalBill (arcs (dilate m hα ht) leaf (freeCopies c)) f x a =
      t * pay (fun y j ↦ arc α y (leaf j)) x a + paid f a := by
  rw [totalBill,free_bill _ (fun _ ↦ rfl),pay,mul_sum]
  rfl

private theorem unit_gap (hα : 1 ≤ α) {x : Fin n → FullStar m}
    {a : Fin n → Slot c} (h : ∀ r, ∃ j, x r = leaf j)
    (u : 0 < pay (fun y j ↦ arc α y (leaf j)) x a) :
    1 ≤ pay (fun y j ↦ arc α y (leaf j)) x a := by
  by_cases e : ∀ r, x r = leaf (a r).1
  · exact False.elim (u.ne (sum_eq_zero fun r _ ↦ by simp [e,arc]).symm)
  push Not at e
  obtain ⟨r,hr⟩ := e
  apply le_trans _ (point_le (fun y j ↦ (starMetric univ hα).pos y (leaf j)) r)
  change 1 ≤ arc α (x r) (leaf (a r).1)
  obtain ⟨j,hj⟩ := h r
  rw [arc,ite_eq_right hr,hj]
  simp [arm]
  linarith

/-- With the entire vector fixed, pick a scale before seeing the policy. -/
theorem prescribed [NeZero m] (c : Supply m) (f : Fees m) (hα : 1 ≤ α)
    (R : ℝ) (hr : R < 1 + ((m:ℝ)-1)*(1+α)) :
    ∃ (t : ℝ) (ht : 0 < t), ∀ p : Policy (FullStar m) c, Legal p →
      let T := arcs (dilate m hα ht) leaf (freeCopies c)
      ∃ (n : ℕ) (x : Fin n → FullStar m) (a : Fin n → Slot c),
        n ≤ c.total ∧ Injective a ∧ R * totalBill T f x a < totalBill T f x (run p x) := by
  let B := 1 + ((m:ℝ)-1)*(1+α)
  let Q := max R 0
  let P := ∑ j, f.fee j
  have hm : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.mpr hm) (by linarith))
  have hq : Q < B := max_lt hr hB
  have q := le_max_right R (0:ℝ)
  obtain ⟨t,h⟩ := exists_gt (max 0 (max (Q*P) (Q*P/(B-Q))))
  obtain ⟨ht,h1,h2⟩ := (max_lt_iff.mp h).imp_right max_lt_iff.mp
  have ht' := (div_lt_iff₀ (sub_pos.mpr hq)).mp h2
  refine ⟨t,ht,fun p hp ↦ ?_⟩
  let T := arcs (dilate m hα ht) leaf (freeCopies c)
  let w := fun (y : FullStar m) (j : Fin m) ↦ arc α y (leaf j)
  have bound {n} (x : Fin n → FullStar m) (a : Fin n → Slot c) :
      R * totalBill T f x a ≤ Q * (t * pay w x a + P) := by
    have l : 0 ≤ totalBill T f x a := by
      rw [formula]
      exact add_nonneg (mul_nonneg ht.le (pay_nonneg (fun y j ↦
        (starMetric univ hα).pos y (leaf j)))) (sum_nonneg fun _ _ ↦ f.pos _)
    apply (mul_le_mul_of_nonneg_right (le_max_left _ _) l).trans
    apply mul_le_mul_of_nonneg_left _ q
    rw [formula]
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ f.pos _)
  have low {n} (x : Fin n → FullStar m) :
      t * pay w x (run p x) ≤ totalBill T f x (run p x) := by
    rw [formula]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ f.pos _)
  rcases sharp_directed c univ univ_nonempty hα p hp with
    ⟨n,x,a,hn,ha,e,u,hx,_⟩ | ⟨r,hR,n,x,_,hn,_,⟨a,ha⟩,ho,u⟩
  · refine ⟨n,x,a,hn,ha.1,(bound x a).trans_lt (lt_of_lt_of_le ?_ (low x))⟩
    change pay w x a = 0 at e
    rw [e,mul_zero,zero_add]
    exact h1.trans_le (le_mul_of_one_le_right ht.le
      (unit_gap hα (fun i ↦ ⟨_,(hx i).1⟩) u))
  refine ⟨n,x,a,hn,ha.1,(bound x a).trans_lt (lt_of_lt_of_le ?_ (low x))⟩
  rw [show pay w x a = 1 from (ho a ha).1,show pay w x (run p x) = r from u]
  have br : B ≤ r := by simpa [B] using hR
  linarith only [ht',mul_le_mul_of_nonneg_left br ht.le]

end OnlineTransportation.WFA.Active
