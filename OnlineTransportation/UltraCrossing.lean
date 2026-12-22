module

public import OnlineTransportation.UltraWork

/-!
# Counting crossings at a fixed distance level

Choose the first unpaid exit charged to each comparison site. All blocks
exhausted by then give a cut whose online exits are bounded by the number
of comparison crossings.
`crossing` counts at a single positive level without rounding distances.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Ultrametric
open Function Finset

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
  {c : Supply m} {v : Fin m → X} {x : Fin n → X}
  {a b : Fin n → Slot c} {p : Policy X c} {γ : ℝ}
  {D : ℝ}

private def hit (v : Fin m → X) (x : Fin n → X) (D : ℝ)
    (a : Fin n → Slot c) (r : Fin n) : ℝ :=
  if D ≤ dist (x r) (v (a r).1) then 1 else 0

private def Exit (v : Fin m → X) (x : Fin n → X) (D : ℝ)
    (a b : Fin n → Slot c) (j : Fin m) (r : Fin n) :=
  (b r).1 = j ∧ dist (x r) (v j) < D ∧ D ≤ dist (x r) (v (a r).1)

private def Full (v : Fin m → X) (D : ℝ) (a : Fin n → Slot c) (t : Fin n) (j : Fin m) :=
  ∀ k : Slot c, dist (v j) (v k.1) < D → ∃ s, t < s ∧ a s = k

open scoped Classical

private def tick (P : Prop) : ℝ := if P then 1 else 0

omit [IsUltrametricDist X] in
private theorem full_used (hd : 0 < D) {t : Fin n} {i : Slot c} (h : Full v D a t i.1) :
    ∃ s, t < s ∧ a s = i := h i (by rwa [dist_self])

private theorem exhausted (he : External v x a) (ho : Ordered v x a)
    {r : Fin n} {j : Fin m} (hj : dist (x r) (v j) < D)
    (h : D ≤ dist (x r) (v (a r).1)) : Full v D a r j := by
  intro k hk
  have u := (dist_triangle_max (x r) (v j) (v k.1)).trans_lt (max_lt hj hk)
  by_cases e : k ∈ used a
  · obtain ⟨s,rfl⟩ := mem_used.mp e
    exact ⟨s,lt_of_not_ge fun g ↦ u.not_ge (h.trans (ho r s g)),rfl⟩
  exact (u.not_ge (h.trans (he k e r))).elim

private theorem enters (ha : Injective a) (he : External v x a) (ho : Ordered v x a)
    (hd : 0 < D) {t r : Fin n} (h : Full v D a t (a r).1)
    (hb : dist (x r) (v (b r).1) < D) : Full v D a t (b r).1 := by
  obtain ⟨s,hs,e⟩ := full_used hd h
  obtain rfl := ha e
  intro k hk
  by_cases g : D ≤ dist (x s) (v (a s).1)
  · obtain ⟨u,hu,hu'⟩ := exhausted he ho hb g k hk
    exact ⟨u,hs.trans hu,hu'⟩
  apply h
  have d := (dist_triangle_max (x s) (v (b s).1) (v k.1)).trans_lt (max_lt hb hk)
  apply (dist_triangle_max _ (x s) _).trans_lt
  rw [dist_comm _ (x s)]
  exact max_lt (lt_of_not_ge g) d

omit [IsUltrametricDist X] in
private theorem cut (ha : Injective a) (hb : Injective b) (hd : 0 < D) (t : Fin n) :
    (∑ r, tick (Full v D a t (b r).1)) ≤ ∑ r, tick (Full v D a t (a r).1) := by
  let f := fun i : Slot c ↦ tick (Full v D a t i.1)
  have h (i) : 0 ≤ f i := by unfold f tick; split <;> norm_num
  have u : ∑ i ∈ used b, f i ≤ ∑ i ∈ used a, f i := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ h _))
    apply le_of_eq
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have g : ¬ Full v D a t i.1 := by
      intro d
      obtain ⟨s,_,e⟩ := full_used hd d
      exact hi (mem_used.mpr ⟨s,e⟩)
    simp [f,tick,g]
  rwa [used,used,sum_image ha.injOn,sum_image hb.injOn] at u

private theorem per_site (ha : Injective a) (hb : Injective b) (he : External v x a)
    (ho : Ordered v x a) (hd : 0 < D) (j : Fin m) :
    (∑ r, tick (Exit v x D a b j r)) ≤ ∑ r, hit v x D b r := by
  by_cases g : ∃ r, Exit v x D a b j r
  · obtain ⟨t,h,hmax⟩ := (univ.filter (Exit v x D a b j)).exists_max_image id
      (by obtain ⟨r,e⟩ := g; exact ⟨r,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    obtain ⟨_,hl,hu⟩ := (mem_filter.mp h).2
    have hf := exhausted he ho hl hu
    have step (r : Fin n) :
        tick (Exit v x D a b j r) + tick (Full v D a t (a r).1) ≤
          hit v x D b r + tick (Full v D a t (b r).1) := by
      have u : Exit v x D a b j r → ¬Full v D a t (a r).1 := by
        intro e f
        obtain ⟨s,hs,d⟩ := full_used hd f
        exact hs.not_ge (ha d ▸ hmax r (mem_filter.mpr ⟨mem_univ _,e⟩))
      have w : Exit v x D a b j r → Full v D a t (b r).1 := by
        intro e
        rw [e.1]
        exact hf
      have z := enters (b := b) ha he ho hd (t := t) (r := r)
      unfold tick hit
      split_ifs <;> first | norm_num1; done | grind
    have d := sum_le_sum (s := univ) fun r _ ↦ step r
    rw [sum_add_distrib,sum_add_distrib] at d
    linarith only [d,cut (v := v) ha hb hd t]
  push Not at g
  apply sum_le_sum
  intro r _
  simp only [tick,g,ite_false,hit]
  split <;> norm_num

omit [IsUltrametricDist X] in
private theorem last (ha : Injective a) (hb : Injective b) (hn : 0 < n) :
    ∃ i ∈ used b, ∀ r, a r = i → r.val = 0 := by
  by_cases h : used b ⊆ used a
  · have u := eq_of_subset_of_card_le h (by rw [used_card ha,used_card hb])
    rw [u]
    exact ⟨a ⟨0,hn⟩,mem_used.mpr ⟨_,rfl⟩,fun r e ↦ congrArg Fin.val (ha e)⟩
  obtain ⟨i,hi,hu⟩ := not_subset.mp h
  exact ⟨i,hi,fun r e ↦ (hu (mem_used.mpr ⟨r,e⟩)).elim⟩

/-- Count threshold crossings before combining levels. -/
theorem crossing (ha : Injective a) (hb : Injective b) (he : External v x a)
    (ho : Ordered v x a) (hd : 0 < D) :
    (∑ r, if D ≤ dist (x r) (v (a r).1) then (1:ℝ) else 0) ≤
      (support b).card * ∑ r, if D ≤ dist (x r) (v (b r).1) then (1:ℝ) else 0 := by
  by_cases hn : n = 0
  · subst n; simp
  obtain ⟨i,hi,h⟩ := last ha hb (Nat.pos_of_ne_zero hn)
  have hj : i.1 ∈ support b := mem_image_of_mem _ hi
  let J := (support b).erase i.1
  have step (r : Fin n) : hit v x D a r ≤ hit v x D b r +
      ∑ j ∈ J, tick (Exit v x D a b j r) := by
    have pos (j) (_ : j ∈ J) : 0 ≤ tick (Exit v x D a b j r) := by
      unfold tick; split <;> norm_num
    unfold hit
    split
    next g =>
      split
      · linarith [sum_nonneg pos]
      next l =>
        have u := exhausted he ho (lt_of_not_ge l) g
        have e : (b r).1 ≠ i.1 := by
          intro e
          rw [e] at u
          obtain ⟨s,hs,d⟩ := full_used hd u
          have := h s d
          omega
        have mem : (b r).1 ∈ J := mem_erase.mpr ⟨e,mem_image_of_mem _
          (mem_used.mpr ⟨r,rfl⟩)⟩
        rw [zero_add]
        have G : Exit v x D a b (b r).1 r := ⟨rfl,lt_of_not_ge l,g⟩
        simpa only [tick,ite_eq_left G] using single_le_sum pos mem
    split <;> linarith [sum_nonneg pos]
  have u := sum_le_sum (s := univ) fun r _ ↦ step r
  rw [sum_add_distrib,sum_comm] at u
  have w := sum_le_sum (s := J) fun j _ ↦ per_site ha hb he ho hd j
  rw [sum_const,nsmul_eq_mul,show J.card = _ from card_erase_of_mem hj,
    Nat.cast_sub (card_pos.mpr ⟨_,hj⟩),Nat.cast_one] at w
  change (∑ r, hit v x D a r) ≤ (support b).card * ∑ r, hit v x D b r
  linarith only [u,w]

end OnlineTransportation.WFA.Ultrametric
