module

public import OnlineTransportation.SharpStar

/-!
# Exact rematching in an ambient ultrametric

An optimum minimizing a secondary penalty uses only the occupied columns.
Inside a closed ball centered at a free column, the online image of the rows
stays in that ball. One exchange strictly reduces the penalty otherwise.
`nearest` and `exact_work` cover arbitrary minimizing ties and nonnegative coefficients.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Ultrametric
open Function Finset

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
  {c : Supply m} {v : Fin m → X} {x : Fin n → X}
  {a b : Fin n → Slot c} {p : Policy X c} {γ : ℝ}

/-- The assignment beats each column still free at the end, row by row. -/
def External (v : Fin m → X) (x : Fin n → X) (a : Fin n → Slot c) :=
  ∀ i ∉ used a, ∀ r, dist (x r) (v (a r).1) ≤ dist (x r) (v i.1)

/-- An earlier row could have taken the slot assigned to any later row. -/
def Ordered (v : Fin m → X) (x : Fin n → X) (a : Fin n → Slot c) :=
  ∀ r s, s ≤ r → dist (x r) (v (a r).1) ≤ dist (x r) (v (a s).1)

private def penalty (v : Fin m → X) (x : Fin n → X) (a b : Fin n → Slot c) :=
  ∑ r, if b r ∈ used a then (0:ℝ) else (dist (x r) (v (b r).1) + 1)⁻¹

private theorem improve (ha : Injective a) (he : External v x a)
    (hb : Injective b) (r : Fin n) (hr : b r ∉ used a) :
    ∃ d : Fin n → Slot c, Injective d ∧ cost v x d ≤ cost v x b ∧
      penalty v x a d < penalty v x a b := by
  let i := b r
  let R := dist (x r) (v i.1)
  let B := univ.filter fun s ↦ dist (x s) (v i.1) ≤ R
  have hrB : r ∈ B := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  have hh : ¬ B.image a ⊆ B.image b := by
    intro h
    have e := eq_of_subset_of_card_le h
      (by rw [card_image_of_injective _ ha,card_image_of_injective _ hb])
    exact hr (image_subset_image (subset_univ B) (e.symm ▸ mem_image_of_mem b hrB))
  obtain ⟨j,hj,hn⟩ := not_subset.mp hh
  have hj' : j ∈ used a := image_subset_image (subset_univ B) hj
  have ne : i ≠ j := fun e ↦ hr (show i ∈ used a from e.symm ▸ hj')
  have dj : dist (v j.1) (v i.1) ≤ R := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
    have u := (mem_filter.mp hs).2
    apply (dist_triangle_max _ (x s) _).trans
    rw [dist_comm _ (x s)]
    exact max_le ((he i hr s).trans u) u
  let d := Equiv.swap i j ∘ b
  have hd : Injective d := (Equiv.swap i j).injective.comp hb
  have dr : d r = j := Equiv.swap_apply_left _ _
  have outside (s) (h : b s = j) : R < dist (x s) (v i.1) := by
    by_contra! e
    exact hn (mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,e⟩,h⟩)
  have fixed (s) (h : s ≠ r) (g : b s ≠ j) : d s = b s :=
    Equiv.swap_apply_of_ne_of_ne (hb.ne h) g
  refine ⟨d,hd,sum_le_sum ?_,?_⟩
  · intro s _
    by_cases e : s = r
    · subst s
      rw [dr]
      apply (dist_triangle_max _ (v i.1) _).trans
      rw [dist_comm (v i.1) (v j.1)]
      exact max_le le_rfl dj
    by_cases h : b s = j
    · rw [show d s = i by simp [d,h],h]
      exact (le_max_iff.mp (dist_triangle_max (x s) (v j.1) (v i.1))).resolve_right
        (not_le.mpr (dj.trans_lt (outside _ h)))
    rw [fixed s e h]
  let f := fun (s : Fin n) (k : Slot c) ↦
    if k ∈ used a then (0:ℝ) else (dist (x s) (v k.1) + 1)⁻¹
  change (∑ s, f s (d s)) < ∑ s, f s (b s)
  rw [← sum_erase_add _ _ (mem_univ r),← sum_erase_add _ (fun s ↦ f s (b s)) (mem_univ r)]
  have fr : f r (d r) = 0 := by simp [f,dr,hj']
  rw [fr,add_zero]
  by_cases h : ∃ s, b s = j
  · obtain ⟨s,hs⟩ := h
    have sr : s ≠ r := fun e ↦ ne (by subst s; exact hs)
    have sm := mem_erase.mpr ⟨sr,mem_univ s⟩
    rw [← sum_erase_add _ _ sm,← sum_erase_add _ (fun t ↦ f t (b t)) sm]
    have fs : f s (b s) = 0 := by simp [f,hs,hj']
    rw [fs,add_zero]
    apply add_lt_add_of_le_of_lt
    · apply sum_le_sum
      intro t ht
      rw [fixed t (mem_erase.mp (mem_erase.mp ht).2).1
        (fun e ↦ (mem_erase.mp ht).1 (hb (e.trans hs.symm)))]
    rw [show d s = i by simp [d,hs]]
    have g := outside _ hs
    simp only [f,show i ∉ used a from hr,hr,ite_false]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by unfold R i at g; linarith)
  apply lt_add_of_le_of_pos
  · apply sum_le_sum
    intro s hs
    rw [fixed s (mem_erase.mp hs).1 (fun e ↦ h ⟨s,e⟩)]
  simp only [f,hr,ite_false]
  positivity

/-- Pointwise dominance over unused columns suffices for exact optimal work. -/
theorem optimal_work (ha : Injective a) (he : External v x a) (hb : Optimal v x b) :
    W v x (used a) = cost v x b := by
  obtain ⟨M,hM,_,l⟩ := attain (penalty v x a) (s := {d | Optimal v x d}) ⟨b,hb⟩
  have sub : used M ⊆ used a := by
    intro i hi
    obtain ⟨r,rfl⟩ := mem_used.mp hi
    by_contra hn
    obtain ⟨d,hd,hc,hg⟩ := improve ha he hM.1 r hn
    exact hg.not_ge (l d ⟨hd,fun f hf ↦ hc.trans (hM.2 f hf)⟩)
  have e := eq_of_subset_of_card_le sub (by rw [used_card hM.1,used_card ha])
  obtain ⟨u,hu,_,eu⟩ := attain_W v x ha
  exact le_antisymm (by rw [← e]; exact (W_le hM.1).trans (hM.2 _ hb.1))
    ((hb.2 u hu).trans_eq eu)

omit [IsUltrametricDist X] in
private theorem extend (he : External v x a) {y : X} {i : Slot c}
    (h : ∀ k ∉ used a, dist y (v i.1) ≤ dist y (v k.1)) :
    External v (push y x) (push i a) := by
  intro k hk
  rw [used_push,mem_insert,not_or] at hk
  exact Fin.forall_fin_succ.mpr ⟨h _ hk.2,he k hk.2⟩

private theorem step (hg : 0 ≤ γ) (ha : Injective a) (he : External v x a)
    (y : X) {i : Slot c} (hi : Best γ v x (used a) y i) :
    ∀ k ∉ used a, dist y (v i.1) ≤ dist y (v k.1) := by
  obtain ⟨j,hj,h⟩ := Set.exists_min_image {k : Slot c | k ∉ used a}
    (fun k ↦ dist y (v k.1)) (Set.toFinite _) ⟨i,hi.1⟩
  have hj' := inj_push.mpr ⟨show j ∉ used a from hj,ha⟩
  have hi' := inj_push.mpr ⟨hi.1,ha⟩
  obtain ⟨b,hb⟩ := exists_optimal v c (push y x) (room hj')
  have hw := optimal_work hj' (extend he h) hb
  obtain ⟨M,hM,_,e⟩ := attain_W v (push y x) hi'
  have g := (hb.2 M hM).trans_eq e
  rw [used_push] at hw g
  have u := hi.2 j hj
  rw [score,score,hw] at u
  intro k hk
  exact le_trans (by linarith only [u,mul_le_mul_of_nonneg_left g hg]) (h k hk)

/-- Every minimizing run has the locality properties of nearest-free service. -/
theorem greedy (hg : 0 ≤ γ) (hp : Minimizes γ v p) (hn : n ≤ c.total) :
    External v x (run p x) ∧ Ordered v x (run p x) := by
  induction x using Fin.consInduction with
  | elim0 => exact ⟨fun _ _ r ↦ r.elim0,fun r ↦ r.elim0⟩
  | @cons n y x ih =>
    have hl := Nat.le_of_succ_le hn
    obtain ⟨he,ho⟩ := ih hl
    have hi := hp x hn y
    rw [run_push]
    refine ⟨extend he (step hg (hp.legal x hl) he y hi),?_⟩
    intro r s h
    cases r using Fin.cases with
    | zero =>
      obtain rfl := nonpos_iff_eq_zero.mp h
      exact le_rfl
    | succ r =>
      cases s using Fin.cases with
      | zero => exact he _ hi.1 r
      | succ s => exact ho r s (Fin.succ_le_succ_iff.mp h)

/-- Every minimizing choice is nearest free. -/
theorem nearest (hg : 0 ≤ γ) (hp : Minimizes γ v p)
    (hn : n < c.total) (y : X) (k : Slot c) (hk : k ∉ used (run p x)) :
    dist y (v (p n x (run p x) y).1) ≤ dist y (v k.1) :=
  step hg (hp.legal x hn.le) (greedy hg hp hn.le).1 y (hp x hn y) k hk

/-- The work on occupied slots equals unrestricted optimum at every prefix. -/
theorem exact_work (hg : 0 ≤ γ) (hp : Minimizes γ v p)
    (hn : n ≤ c.total) (ha : Optimal v x a) :
    W v x (used (run p x)) = cost v x a :=
  optimal_work (hp.legal x hn) (greedy hg hp hn).1 ha

end OnlineTransportation.WFA.Ultrametric
