module

public import OnlineTransportation.ScaleStar

/-!
# Two sites give the same sharp bound at every nonnegative weight

`rescale` gives the same minimizers. `pair_bound` and `pair_sharp` give the factor three.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Pair
open Function Finset

variable {n : ℕ} {X : Type*} [PseudoMetricSpace X] {c : Supply 2}
  {v : Fin 2 → X} {p : Policy X c} {γ : ℝ} {x : Fin n → X}

/-- Every row in the prefix beats every slot still available. -/
private def Near (v : Fin 2 → X) (x : Fin n → X) (a : Fin n → Slot c) :=
  ∀ i ∉ used a, ∀ r, dist (x r) (v (a r).1) ≤ dist (x r) (v i.1)

private theorem step (hg : 0 ≤ γ) (hp : Minimizes γ v p) (hn : n < c.total)
    (hx : Near v x (run p x)) (y : X) (j : Slot c) (hj : j ∉ used (run p x)) :
    let i := p n x (run p x) y
    dist y (v i.1) ≤ dist y (v j.1) ∧
      W v (push y x) (insert i (used (run p x))) ≤
        W v (push y x) (insert j (used (run p x))) := by
  let a := run p x
  let i := p n x a y
  have hi : i ∉ used a := (hp x hn y).1
  have ha := hp.legal x hn.le
  have low (k : Slot c) (hk : k ∉ used a) :
      ∃ M, Injective M ∧ used M = insert k (used a) ∧
        cost v (push y x) M = W v (push y x) (insert k (used a)) := by
    simpa only [used_push] using attain_W v (push y x) (inj_push.mpr ⟨hk,ha⟩)
  have up (k : Slot c) (hk : k ∉ used a) :
      W v (push y x) (insert k (used a)) ≤ dist y (v k.1) + cost v x a := by
    simpa only [used_push,cost_push] using
      W_le (x := push y x) (v := v) (inj_push.mpr ⟨hk,ha⟩)
  by_cases e : i.1 = j.1
  · refine ⟨le_of_eq (congrArg (fun z ↦ dist y (v z)) e),?_⟩
    obtain ⟨M,hM,em,hm⟩ := low j hj
    let f := Equiv.swap j i
    have h : (used a).image f = used a := by
      conv_rhs => rw [← image_id (s := used a)]
      apply image_congr
      intro k hk
      exact Equiv.swap_apply_of_ne_of_ne (fun e ↦ hj (e ▸ hk)) (fun e ↦ hi (e ▸ hk))
    have eq : used (f ∘ M) = insert i (used a) := by
      change univ.image (f ∘ M) = _
      rw [← image_image,← used,em,image_insert,h]
      simp [f]
    have d := W_le (x := push y x) (v := v) (f.injective.comp hM)
    rw [eq] at d
    refine d.trans_eq (Eq.trans ?_ hm)
    apply sum_congr rfl
    intro r _
    have E : (f (M r)).1 = (M r).1 := by
      by_cases u : M r = i
      · simp [u,f,e]
      by_cases w : M r = j
      · simp [w,f,e]
      rw [show f (M r) = _ from Equiv.swap_apply_of_ne_of_ne w u]
    simp only [comp_apply,E]
  have prev (b : Fin n → Slot c) : cost v x a ≤ cost v x b := by
    apply sum_le_sum
    intro r _
    have h : (b r).1 = i.1 ∨ (b r).1 = j.1 := by omega
    rcases h with h|h
    · rw [h]; exact hx i hi r
    rw [h]; exact hx j hj r
  have bound (k : Slot c) (hk : k ∉ used a) :
      min (dist y (v i.1)) (dist y (v j.1)) + cost v x a ≤
        W v (push y x) (insert k (used a)) := by
    obtain ⟨M,_,_,hm⟩ := low k hk
    obtain ⟨l,b,rfl⟩ := Fin.exists_cons M
    rw [← hm,cost_push]
    refine add_le_add ?_ (prev b)
    have h : l.1 = i.1 ∨ l.1 = j.1 := by omega
    rcases h with h|h
    · rw [h]; exact min_le_left _ _
    rw [h]; exact min_le_right _ _
  have d : dist y (v i.1) ≤ dist y (v j.1) := by
    by_contra! ne
    have l := bound i hi
    rw [min_eq_right ne.le] at l
    have h := (hp x hn y).2 j hj
    unfold score at h
    linarith only [h,ne,mul_le_mul_of_nonneg_left ((up j hj).trans l) hg]
  have l := bound j hj
  rw [min_eq_left d] at l
  exact ⟨d,(up i hi).trans l⟩

private theorem near (hg : 0 ≤ γ) (hp : Minimizes γ v p) (hn : n ≤ c.total) :
    Near v x (run p x) := by
  induction x using Fin.consInduction with
  | elim0 => exact fun _ _ r ↦ r.elim0
  | @cons n y x ih =>
    have h := ih (by omega)
    rw [run_push]
    intro j hj
    rw [used_push,mem_insert,not_or] at hj
    exact Fin.forall_fin_succ.mpr ⟨(step hg hp hn h y j hj.2).1,h j hj.2⟩

/-- On a pair the minimizing policies agree as sets for all nonnegative weights. -/
theorem rescale (hg : 0 ≤ γ) (hp : Minimizes γ v p) {δ : ℝ} (hd : 0 ≤ δ) :
    Minimizes δ v p := by
  intro n x hn y
  refine ⟨(hp x hn y).1,fun j hj ↦ ?_⟩
  obtain ⟨u,w⟩ := step hg hp hn (near hg hp hn.le) y j hj
  exact add_le_add u (mul_le_mul_of_nonneg_left w hd)

/-- Two sites, arbitrary capacities, each prefix and comparator. -/
theorem pair_bound (hg : 0 ≤ γ) (hp : Minimizes γ v p)
    {a : Fin n → Slot c} (ha : Injective a) :
    cost v x (run p x) ≤ 3 * cost v x a := by
  have h := uniform_bound (rescale hg hp zero_le_one) (x := x) (room ha) ha
  norm_num at h
  exact h

open Active Active.Point

/-- Equality for each supply on a unit two-leaf star. -/
theorem pair_sharp (c : Supply 2) (p : Policy (Radial (univ : Finset (Fin 2))) c)
    (hg : 0 ≤ γ) (hp : Minimizes γ leaf p) :
    Witness leaf hub (fun y j ↦ dist y (leaf j)) univ p 3 := by
  have h := scale_star c univ univ_nonempty p hg hp
  norm_num at h
  exact h

end OnlineTransportation.WFA.Pair
