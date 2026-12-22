module

public import OnlineTransportation.UltraSharp
public import OnlineTransportation.SupportClasses

/-!
# Count one exit budget per occupied block of the comparator

`block_crossing` counts open balls at a fixed threshold. `block_bound` sums the gaps.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Ultrametric.Blocks
open Function Finset

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
  {c : Supply m} {v : Fin m → X} {x : Fin n → X}
  {a b : Fin n → Slot c} {p : Policy X c} {γ D : ℝ}

/-- Below a positive cut use one representative per open ball. -/
def block (v : Fin m → X) (hd : 0 < D) :=
  Classes.rep (fun i j ↦ dist (v i) (v j) < D) (fun _ ↦ by simpa using hd)

omit [IsUltrametricDist X] in
private theorem close (hd : 0 < D) (i : Fin m) : dist (v i) (v (block v hd i)) < D :=
  Classes.related (R := fun i j ↦ dist (v i) (v j) < D) _ _

theorem block_eq (hd : 0 < D) (i j : Fin m) :
    block v hd i = block v hd j ↔ dist (v i) (v j) < D := by
  constructor
  · intro e
    have h := close (v := v) hd i
    rw [e] at h
    apply (dist_triangle_max _ (v (block v hd j)) _).trans_lt
    rw [dist_comm _ (v j)]
    exact max_lt h (close hd j)
  intro h
  apply Classes.same
  intro k
  constructor
  · intro e
    apply (dist_triangle_max _ (v i) _).trans_lt
    rw [dist_comm (v j) (v i)]
    exact max_lt h e
  exact fun e ↦ (dist_triangle_max _ (v j) _).trans_lt (max_lt h e)

private def hit (v : Fin m → X) (x : Fin n → X) (D : ℝ)
    (a : Fin n → Slot c) (r : Fin n) : ℝ :=
  if D ≤ dist (x r) (v (a r).1) then 1 else 0

private def Exit (v : Fin m → X) (x : Fin n → X) (hd : 0 < D)
    (a b : Fin n → Slot c) (j : Fin m) (r : Fin n) :=
  block v hd (b r).1 = j ∧ dist (x r) (v (b r).1) < D ∧ D ≤ dist (x r) (v (a r).1)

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
    (∑ r, tick (Exit v x hd a b j r)) ≤ ∑ r, hit v x D b r := by
  by_cases g : ∃ r, Exit v x hd a b j r
  · obtain ⟨t,h,hmax⟩ := (univ.filter (Exit v x hd a b j)).exists_max_image id
      (by obtain ⟨r,e⟩ := g; exact ⟨r,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    obtain ⟨eq,hl,hu⟩ := (mem_filter.mp h).2
    have hf := exhausted he ho hl hu
    have step (r : Fin n) :
        tick (Exit v x hd a b j r) + tick (Full v D a t (a r).1) ≤
          hit v x D b r + tick (Full v D a t (b r).1) := by
      have u : Exit v x hd a b j r → ¬Full v D a t (a r).1 := by
        intro e f
        obtain ⟨s,hs,d⟩ := full_used hd f
        exact hs.not_ge (ha d ▸ hmax r (mem_filter.mpr ⟨mem_univ _,e⟩))
      have w : Exit v x hd a b j r → Full v D a t (b r).1 := by
        intro e k hk
        have same := (block_eq (v := v) hd _ _).mp (eq.trans e.1.symm)
        exact hf k ((dist_triangle_max _ _ _).trans_lt (max_lt same hk))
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
theorem block_crossing (ha : Injective a) (hb : Injective b) (he : External v x a)
    (ho : Ordered v x a) (hd : 0 < D) :
    (∑ r, if D ≤ dist (x r) (v (a r).1) then (1:ℝ) else 0) ≤
      ((support b).image (block v hd)).card *
        ∑ r, if D ≤ dist (x r) (v (b r).1) then (1:ℝ) else 0 := by
  by_cases hn : n = 0
  · subst n; simp
  obtain ⟨i,hi,h⟩ := last ha hb (Nat.pos_of_ne_zero hn)
  have hj : block v hd i.1 ∈ (support b).image (block v hd) :=
    mem_image_of_mem _ (mem_image_of_mem _ hi)
  let J := ((support b).image (block v hd)).erase (block v hd i.1)
  have step (r : Fin n) : hit v x D a r ≤ hit v x D b r +
      ∑ j ∈ J, tick (Exit v x hd a b j r) := by
    have pos (j) (_ : j ∈ J) : 0 ≤ tick (Exit v x hd a b j r) := by
      unfold tick; split <;> norm_num
    unfold hit
    split
    next g =>
      split
      · linarith [sum_nonneg pos]
      next l =>
        have u := exhausted he ho (lt_of_not_ge l) g
        have e : block v hd (b r).1 ≠ block v hd i.1 := by
          intro e
          obtain ⟨s,hs,d⟩ := u i ((block_eq hd _ _).mp e)
          have := h s d
          omega
        have mem : block v hd (b r).1 ∈ J := mem_erase.mpr
          ⟨e,mem_image_of_mem _ (mem_image_of_mem _ (mem_used.mpr ⟨r,rfl⟩))⟩
        rw [zero_add]
        have G : Exit v x hd a b (block v hd (b r).1) r := ⟨rfl,lt_of_not_ge l,g⟩
        simpa only [tick,ite_eq_left G] using single_le_sum pos mem
    split <;> linarith [sum_nonneg pos]
  have u := sum_le_sum (s := univ) fun r _ ↦ step r
  rw [sum_add_distrib,sum_comm] at u
  have w := sum_le_sum (s := J) fun j _ ↦ per_site ha hb he ho hd j
  rw [sum_const,nsmul_eq_mul,show J.card = _ from card_erase_of_mem hj,
    Nat.cast_sub (card_pos.mpr ⟨_,hj⟩),Nat.cast_one] at w
  change (∑ r, hit v x D a r) ≤ ((support b).image (block v hd)).card * ∑ r, hit v x D b r
  linarith only [u,w]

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

/-- Positive distances that occur on either assignment. -/
def cuts (v : Fin m → X) (x : Fin n → X) (a b : Fin n → Slot c) :=
  (univ.image (fun r ↦ dist (x r) (v (a r).1)) ∪
    univ.image (fun r ↦ dist (x r) (v (b r).1))).filter fun d ↦ 0 < d

/-- Number of comparison blocks below the cut. -/
def count (v : Fin m → X) (a : Fin n → Slot c) (d : ℝ) :=
  if h : 0 < d then ((support a).image (block v h)).card else 0

/-- Sum the crossings with the successive gaps between positive levels, starting at zero.
The prefix identities determine those gaps uniquely. -/
theorem block_bound (hg : 0 ≤ γ) (hp : Minimizes γ v p) (ha : Injective a) :
    let S := cuts v x (run p x) a
    ∃ w : ℝ → ℝ, (∀ d ∈ S, 0 ≤ w d) ∧ (∀ y ∈ S,
      (∑ d ∈ S, w d * (if d ≤ y then 1 else 0)) = y) ∧
      cost v x (run p x) ≤ ∑ d ∈ S, w d * (count v a d *
        ∑ r, if d ≤ dist (x r) (v (a r).1) then (1:ℝ) else 0) := by
  intro S
  obtain ⟨w,hw,he⟩ := levels S (fun _ h ↦ (mem_filter.mp h).2)
  refine ⟨w,hw,he,?_⟩
  obtain ⟨hext,hord⟩ := greedy hg hp (x := x) (room ha)
  let f := fun r ↦ dist (x r) (v (run p x r).1)
  have eq : (∑ d ∈ S, w d * ∑ r, if d ≤ f r then (1:ℝ) else 0) = cost v x (run p x) := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rcases (show 0 ≤ f r from dist_nonneg).eq_or_lt with e|e
    · change _ = f r
      rw [← e]
      exact sum_eq_zero fun d hd ↦ by rw [ite_eq_right (mem_filter.mp hd).2.not_ge,mul_zero]
    exact he _ (mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ _)),e⟩)
  rw [← eq]
  apply sum_le_sum
  intro d hd
  have pos := (mem_filter.mp hd).2
  rw [count,dite_eq_left pos]
  exact mul_le_mul_of_nonneg_left
    (block_crossing (hp.legal x (room ha)) ha hext hord pos) (hw d hd)

end OnlineTransportation.WFA.Ultrametric.Blocks
