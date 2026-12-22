module

public import OnlineTransportation.Marginal

/-!
# Threshold admission with hard capacities and once-only fees

The threshold minimizes base cost plus a maximum. Both actual bills pay the
sum on the sites used. The invariant pays for every eligible site.
`threshold` gives a legal rule, `invariant` its prefix account and `opening` the cost bound.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Priced
open Function Finset

variable {m n : ℕ} {c : Supply m} {X : Type*} {x : Fin n → X}
  {a : Fin n → Slot c} {p : Policy X c} {E : Menu X m}
  {J : Finset (Fin m)}

/-- Nonnegative fees paid when a site first serves a request. -/
structure Fees (m : ℕ) where
  fee : Fin m → ℝ
  pos : ∀ i, 0 ≤ fee i

variable (T : Tariff X c) (f : Fees m)

/-- Sum of distinct opening fees. -/
def paid (a : Fin n → Slot c) := ∑ j ∈ support a, f.fee j

/-- Actual charged bill. -/
def totalBill (x : Fin n → X) (a : Fin n → Slot c) := bill T x a + paid f a

/-- Largest fee with zero included. -/
def peak (J : Finset (Fin m)) :=
  (insert (0 : ℝ) (J.image f.fee)).max' (insert_nonempty _ _)

/-- Prefix threshold. -/
def L (x : Fin n → X) := sInf ((fun a : Fin n → Slot c ↦
  base T x a + peak f (support a)) '' {a | Injective a})

/-- Sites at or below the threshold. -/
def eligible : Menu X m := fun x ↦ univ.filter fun j ↦ f.fee j ≤ L T f x

/-- Aggregate unused allowance of all eligible sites at a given threshold. -/
def budget (b : ℝ) := ∑ j, max (b - f.fee j) 0

theorem support_push (i : Slot c) :
    support (push i a) = insert i.1 (support a) := by
  rw [support,used_push,image_insert,support]

/-- Payment is triggered precisely by the first occurrence of a site. -/
theorem first_use (i : Slot c) : paid f (push i a) =
    (if i.1 ∈ support a then 0 else f.fee i.1) + paid f a := by
  rw [paid,support_push,paid]
  split
  next h => rw [insert_eq_of_mem h,zero_add]
  next h => exact sum_insert h

theorem peak_pos (J : Finset (Fin m)) : 0 ≤ peak f J :=
  le_max' _ _ (mem_insert_self _ _)

theorem peak_ge {i : Fin m} (h : i ∈ J) : f.fee i ≤ peak f J :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ h))

theorem peak_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ J, f.fee i ≤ b) : peak f J ≤ b := by
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl | hi
  · exact hb
  obtain ⟨i,hm,rfl⟩ := mem_image.mp hi
  exact h i hm

theorem min_L (x : Fin n → X) (hn : n ≤ c.total) :
    ∃ a : Fin n → Slot c, Injective a ∧ base T x a + peak f (support a) = L T f x := by
  obtain ⟨a,h,e,_⟩ := attain (fun a ↦ base T x a + peak f (support a))
    (s := {a | Injective a}) (feasible hn)
  exact ⟨a,h,e⟩

theorem L_le (ha : Injective a) : L T f x ≤ base T x a + peak f (support a) := by
  obtain ⟨_,_,e,h⟩ := attain (fun a ↦ base T x a + peak f (support a))
    (s := {b | Injective b}) ⟨a,ha⟩
  exact e.ge.trans (h a ha)

theorem L_pos (hn : n ≤ c.total) : 0 ≤ L T f x := by
  obtain ⟨a,_,e⟩ := min_L T f x hn
  rw [← e]
  exact add_nonneg (base_pos T) (peak_pos _ _)

/-- The threshold cannot decrease on adding one more request. -/
theorem L_mono (y : X) (hn : n < c.total) : L T f x ≤ L T f (push y x) := by
  obtain ⟨a,ha,e⟩ := min_L T f (push y x) hn
  obtain ⟨i,a,rfl⟩ := Fin.exists_cons a
  rw [← e,base_push,support_push]
  exact (L_le T f (inj_push.mp ha).2).trans
    (add_le_add (le_add_of_nonneg_left (edge_pos T y i))
      (peak_le f (peak_pos f _) fun _ h ↦ peak_ge f (mem_insert_of_mem h)))

theorem admitted {j : Fin m} : j ∈ eligible T f x ↔ f.fee j ≤ L T f x := by
  simp [eligible]

/-- Enough eligible capacity at every stop, even with arbitrary past decisions. -/
theorem threshold [NeZero m] : ∃ p : Policy X c, Legal p ∧ Rule T (eligible T f) p := by
  apply policy
  intro n x hn
  obtain ⟨a,ha,e⟩ := min_L T f x hn
  refine ⟨a,ha,fun r ↦ (admitted T f).mpr ?_⟩
  rw [← e]
  exact (peak_ge f ((fits_support ha).2 r)).trans (le_add_of_nonneg_left (base_pos T))

/-- Every site already used remains eligible at the current threshold. -/
theorem stays (hp : Rule T (eligible T f) p) (hn : n ≤ c.total) :
    support (run p x) ⊆ eligible T f x := by
  induction x using Fin.consInduction with
  | elim0 => simp [support,used]
  | cons y x ih =>
    rw [run_push,support_push]
    refine insert_subset (hp x hn y).2.1 ?_
    intro j hj
    exact (admitted T f).mpr (((admitted T f).mp (ih (Nat.le_of_succ_le hn) hj)).trans
      (L_mono T f y hn))

theorem budget_mono : Monotone (budget f) :=
  fun _ _ h ↦ sum_le_sum fun _ _ ↦ max_le_max (sub_le_sub h le_rfl) le_rfl

theorem budget_gain (J : Finset (Fin m)) {C : ℝ} (h : 0 ≤ C) :
    budget f (peak f J) + J.card * C ≤ budget f (C + peak f J) := by
  let g := fun j ↦ max (C + peak f J - f.fee j) 0 - max (peak f J - f.fee j) 0
  have u : ∑ _j ∈ J, C ≤ ∑ j, g j := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := g) (subset_univ J) ?_)
    · apply sum_le_sum
      intro j hj
      unfold g
      rw [max_eq_left (sub_nonneg.mpr (peak_ge f hj))]
      linarith [le_max_left (C + peak f J - f.fee j) 0]
    intro j _ _
    exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  simp only [g, sum_const, nsmul_eq_mul, sum_sub_distrib] at u
  unfold budget
  linarith only [u]

private def Cut (p : Policy X c) (x : Fin n → X) :=
  ∀ J : Finset (Fin m), ∃ (l : ℕ) (z : Fin l → X),
    Trail (eligible T f) J z x ∧ D T p z ≤ (T.α+1) * budget f (peak f J)

private theorem induction_bound (hp : Rule T (eligible T f) p) (hn : n ≤ c.total) :
    D T p x ≤ (T.α+1) * budget f (L T f x) ∧ Cut T f p x := by
  have hα : 0 ≤ T.α+1 := add_nonneg (alpha_pos T) zero_le_one
  have pos (b : ℝ) : 0 ≤ (T.α+1) * budget f b :=
    mul_nonneg hα (sum_nonneg fun _ _ ↦ le_max_right _ _)
  induction x using Fin.consInduction with
  | elim0 =>
    exact ⟨by rw [D_empty]; exact pos _,fun _ ↦ ⟨_,_,.refl,by rw [D_empty]; exact pos _⟩⟩
  | @cons n y x ih =>
    have old := (ih (Nat.le_of_succ_le hn)).2
    have u : D T p (push y x) ≤ (T.α+1) * budget f (L T f (push y x)) := by
      obtain ⟨a,ha,e⟩ := min_L T f (push y x) hn
      obtain ⟨l,z,ht,hz⟩ := old (support a)
      have sub : support a ⊆ eligible T f (push y x) := by
        intro j hj
        rw [admitted,← e]
        exact (peak_ge f hj).trans (le_add_of_nonneg_left (base_pos T))
      have d := interval T hp ha (ht.step y sub)
      rw [← e]
      have g := budget_gain f (support a) (base_pos T (x := push y x) (a := a))
      linarith only [d,hz,mul_le_mul_of_nonneg_left g hα]
    refine ⟨u,fun J ↦ ?_⟩
    by_cases h : peak f J ≤ L T f (push y x)
    · obtain ⟨l,z,ht,hz⟩ := old J
      exact ⟨l,z,ht.step y (fun _ hj ↦ (admitted T f).mpr ((peak_ge f hj).trans h)),hz⟩
    exact ⟨_,_,.refl,u.trans (mul_le_mul_of_nonneg_left (budget_mono f (le_of_not_ge h)) hα)⟩

/-- Strong invariant with the sum of all eligible fees. -/
theorem invariant (hp : Rule T (eligible T f) p) (hn : n ≤ c.total) :
    D T p x + (T.α+1) * (∑ j ∈ eligible T f x, f.fee j) ≤
      (T.α+1) * (eligible T f x).card * L T f x := by
  have h := induction_bound T f hp (x := x) hn
  have e : budget f (L T f x) = ∑ j ∈ eligible T f x, (L T f x - f.fee j) := by
    rw [eligible,sum_filter]
    apply sum_congr rfl
    intro j _
    split
    next g => exact max_eq_left (sub_nonneg.mpr g)
    next g => exact max_eq_right (sub_nonpos.mpr (le_of_not_ge g))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at e
  have d := h.1
  rw [e] at d
  linarith only [d]

/-- The threshold is bounded by any true site bill plus the largest opening fee used. -/
theorem L_bill (ha : Injective a) :
    L T f x ≤ bill T x a + peak f (support a) := by
  obtain ⟨b,hb,hs,h,_⟩ := realize T x ha
  simpa only [hs,h] using L_le T f (x := x) hb

/-- Admission is equivalently computed using true load charges. -/
theorem threshold_attained (hn : n ≤ c.total) :
    ∃ a : Fin n → Slot c, Injective a ∧ bill T x a + peak f (support a) = L T f x := by
  obtain ⟨a,ha,h⟩ := min_L T f x hn
  exact ⟨a,ha,le_antisymm ((add_le_add_left (bill_le T ha) _).trans_eq h) (L_bill T f ha)⟩

theorem L_total (ha : Injective a) : L T f x ≤ totalBill T f x a := by
  refine (L_bill T f ha).trans (add_le_add le_rfl (peak_le f ?_ ?_))
  · exact sum_nonneg fun _ _ ↦ f.pos _
  exact fun _ h ↦ single_le_sum (f := f.fee) (fun i _ ↦ f.pos i) h

/-- Only sites affordable at the stopping prefix enter the coefficient. -/
theorem opening_eligible (hp : Rule T (eligible T f) p) (hn : n ≤ c.total) (ha : Injective a) :
    totalBill T f x (run p x) ≤
      (1 + ((eligible T f x).card - 1 : ℝ)*(T.α+1))*totalBill T f x a := by
  by_cases en : n = 0
  · subst n
    simp [totalBill,bill,paid,support,used,initial,load]
  let B := ∑ j ∈ eligible T f x, f.fee j
  have hα := alpha_pos T
  have h := invariant T f hp (x := x) hn
  have fees : paid f (run p x) ≤ B :=
    sum_le_sum_of_subset_of_nonneg (stays T f hp hn) fun _ _ _ ↦ f.pos _
  obtain ⟨M,hM,hu,e⟩ := attain_work T x (hp.legal x hn)
  have u := L_total T f (x := x) hM
  have pm : paid f M = paid f (run p x) := by rw [paid,paid,support,support,hu]
  rw [totalBill,pm] at u
  have low := u.trans (add_le_add (bill_le T hM) fees)
  rw [e] at low
  let r : Fin n := ⟨0,Nat.pos_of_ne_zero en⟩
  have pos : (1:ℝ) ≤ (eligible T f x).card := by
    have w : (run p x r).1 ∈ eligible T f x :=
      stays T f hp hn (mem_image_of_mem _ (mem_used.mpr ⟨r,rfl⟩))
    exact_mod_cast (one_le_card.mpr ⟨_,w⟩)
  have g : 0 ≤ 1 + ((eligible T f x).card - 1 : ℝ)*(T.α+1) :=
    add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr pos) (by linarith))
  apply le_trans _ (mul_le_mul_of_nonneg_left (L_total T f ha) g)
  rw [D, (realization T hp hn).2] at h
  rw [totalBill]
  unfold B at *
  linarith only [h,fees,mul_le_mul_of_nonneg_left low hα]

/-- Hard capacities and actual first-use fees, at every prefix. -/
theorem opening (hp : Rule T (eligible T f) p) (hn : n ≤ c.total) (ha : Injective a) :
    totalBill T f x (run p x) ≤ (1 + ((m:ℝ)-1)*(T.α+1))*totalBill T f x a := by
  have small : ((eligible T f x).card : ℝ) ≤ m := by exact_mod_cast card_finset_fin_le _
  apply (opening_eligible T f hp hn ha).trans
  have g := (L_pos T f (x := x) hn).trans (L_total T f ha)
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (sub_le_sub small le_rfl) (by linarith [alpha_pos T]))) g

/-- Actual offline optimum with opening fees exists. -/
theorem total_optimal (x : Fin n → X) (hn : n ≤ c.total) :
    ∃ a : Fin n → Slot c, Injective a ∧ ∀ b : Fin n → Slot c, Injective b →
      totalBill T f x a ≤ totalBill T f x b := by
  obtain ⟨a,h,_,l⟩ := attain (totalBill T f x) (s := {b | Injective b}) (feasible hn)
  exact ⟨a,h,l⟩

end OnlineTransportation.WFA.Priced
