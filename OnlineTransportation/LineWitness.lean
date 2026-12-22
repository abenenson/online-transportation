module

public import OnlineTransportation.LineScores
public import OnlineTransportation.SupportChase

/-!
# A forced geometric family at every fixed supply

`line` handles ties between copies and `unit_line` separates all free labels.
The coefficient-one supremum follows by arbitrary positive slack.
`supremum` gives the least upper bound. `exponential` treats subunit coefficients.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Line
open Function Finset

open Active
variable {m n t : ℕ} {c : Supply m} {x : Fin n → ℝ}
  {p : Policy ℝ c} {γ ε : ℝ} {v : Fin m → ℝ} {A : Finset (Slot c)}

private def Ready (c : Supply m) (t k : ℕ) (A : Finset (Slot c)) :=
  (∀ i ∉ A, i.1.val = 0 ∨ k < i.1.val) ∧
  ∀ j ∈ block m t, j.val = 0 ∨ k < j.val → ∃ i ∉ A, i.1 = j

private structure Stage (t : ℕ) (γ ε : ℝ) (p : Policy ℝ c) (k : ℕ)
    (x : Fin n → ℝ) : Prop where
  size : n + (t-k) + 1 = (pool c (block m t)).card
  active : used (run p x) ⊆ pool c (block m t)
  thin : Thin (block m t) (used (run p x))
  ready : Ready c t k (used (run p x))
  strict : Throughout (Strict γ (site t γ ε) p) x
  cost_eq : cost (site t γ ε) x (run p x) = q γ ε k
  top : ∀ r, x r ≤ q γ ε t
  hole : Hole (site t γ ε) 0 (push (q γ ε k) x) (used (run p x))

/-- Strict choices, including every preload step. -/
def Forced (γ : ℝ) (v : Fin m → ℝ) (p : Policy ℝ c) (x : Fin n → ℝ) :=
  Throughout (Strict γ v p) x

/-- Strictness against every other label. -/
def SlotForced (γ : ℝ) (v : Fin m → ℝ) (p : Policy ℝ c) (x : Fin n → ℝ) :=
  Throughout (fun {n} x y ↦ ∀ i ∉ used (run p x), p n x (run p x) y ≠ i →
    score γ v x (used (run p x)) y (p n x (run p x) y) < score γ v x (used (run p x)) y i) x

private theorem play (ht : t < m) (hg : 0 ≤ γ) (he : 0 < ε) (hl : ε < 1)
    (hp : Minimizes γ (site t γ ε) p) (k : ℕ) (hk : k ≤ t) :
    ∃ (n : ℕ) (x : Fin n → ℝ), Stage t γ ε p k x := by
  let J := block m t
  let v := site (m := m) t γ ε
  induction k with
  | zero =>
    obtain ⟨n,x,hn,hx,hs,hb,hf⟩ := preload hp.legal v J (Strict γ v p)
      (fun _ hn hx _ _ hi _ ↦ home hg (ordered _ hg hl).injective hp hn
        (fun r ↦ (hx r).1) hi)
    have hJ : J.card = t+1 := block_card ht
    have h : n ≤ c.total := by have := total c J; omega
    refine ⟨n,x,by
      constructor
      · change _ = (pool c J).card
        omega
      · exact local_sub hx
      · exact hb
      · exact ⟨fun _ _ ↦ by omega,fun j hj _ ↦ hf j hj⟩
      · exact hs
      · rw [q_zero]
        exact sum_eq_zero fun r _ ↦ by rw [(hx r).1,dist_self]
      · intro r
        rw [(hx r).1]
        have g := (mem_filter.mp (hx r).2).2
        unfold v site
        rw [ite_eq_right (not_lt.mpr g)]
        split
        · linarith [positive hg hl t]
        simpa using (increasing hg hl).monotone g
      · rw [q_zero]
        exact start _ (hp.legal _ h) hx⟩
  | succ k ih =>
    obtain ⟨n,x,H⟩ := ih (by omega)
    have hn : n < c.total := by have := total c (block m t); have := H.size; omega
    let j : Fin m := ⟨k+1,by omega⟩
    have hj : j ∈ block m t := mem_filter.mpr ⟨mem_univ _,hk⟩
    obtain ⟨u,hu,eu⟩ := H.ready.2 j hj (Or.inr (Nat.lt_succ_self k))
    obtain ⟨e,s⟩ := force hg he hl (show k ≤ t by omega) hp hn H.hole H.ready.1 hu
      (by rw [eu,ite_eq_right (by omega : k ≠ t)])
    let y := q γ ε k
    let i := p n x (run p x) y
    have ei : i.1 = j := e.trans eu
    have hi : i ∉ used (run p x) := (hp x hn y).1
    have ha : i ∈ pool c (block m t) := mem_pool.mpr (ei.symm ▸ hj)
    have ev : v i.1 = q γ ε (k+1) := by simp [v,ei,site,j,not_lt.mpr hk]
    refine ⟨_,push y x,?_⟩
    constructor
    · have := H.size; omega
    · rw [run_push,used_push]
      exact insert_subset ha H.active
    · rw [run_push,used_push]
      exact H.thin.insert i
    · rw [run_push,used_push]
      constructor
      · intro l h
        have hf := (not_or.mp (mem_insert.not.mp h)).2
        rcases H.ready.1 l hf with g | g
        · exact Or.inl g
        right
        by_contra d
        have el : l.1 = j := Fin.ext (show l.1.val = k+1 by omega)
        have a : l ∈ pool c (block m t) := mem_pool.mpr (el.symm ▸ hj)
        exact h (mem_insert.mpr (Or.inl
          (H.thin (mem_sdiff.mpr ⟨a,hf⟩) (mem_sdiff.mpr ⟨ha,hi⟩) (el.trans ei.symm))))
      intro l hl h
      obtain ⟨b,hb,rfl⟩ := H.ready.2 l hl (by omega)
      refine ⟨b,mem_insert.not.mpr (not_or.mpr ⟨?_,hb⟩),rfl⟩
      intro g
      have d : b.1.val = k+1 := congrArg Fin.val ((congrArg Sigma.fst g).trans ei)
      omega
    · exact throughout.mpr ⟨s,H.strict⟩
    · rw [run_push,cost_push,H.cost_eq]
      change dist y (v i.1) + _ = _
      rw [ev,Real.dist_eq,abs_of_neg (sub_neg.mpr (increasing hg hl (Nat.lt_succ_self k)))]
      ring
    · rw [Fin.forall_fin_succ]
      exact ⟨(increasing hg hl).monotone (by omega : k ≤ t),H.top⟩
    rw [run_push,used_push]
    have g := H.hole.extend hi
    rw [show site t γ ε i.1 = _ from ev] at g
    exact g

/-- The same explicit configuration works simultaneously for all tie rules. -/
def embedding (m t : ℕ) (hg : 0 ≤ γ) (hl : ε < 1) : Fin m ↪ ℝ :=
  ⟨site t γ ε,(ordered t hg hl).injective⟩

/-- All minimizing choices are forced at the site level. This formula also
works above coefficient one. -/
theorem line (c : Supply m) (ht : t < m) (hg : 0 ≤ γ) (he : 0 < ε) (hl : ε < 1)
    (p : Policy ℝ c) (hp : Minimizes γ (embedding m t hg hl) p) :
    let v := embedding m t hg hl
    ∃ (n : ℕ) (x : Fin n → ℝ), n = (pool c (block m t)).card ∧ n ≤ c.total ∧
        Forced γ v p x ∧ (∃ a : Fin n → Slot c, Optimal v x a) ∧
        (∀ a : Fin n → Slot c, Optimal v x a → cost v x a = 1 ∧ support a = block m t) ∧
        cost v x (run p x) = 1 + 2 * (1-ε) * ∑ k ∈ range t, (2/(1+γ))^k := by
  let v := site (m := m) t γ ε
  change Minimizes γ v p at hp
  obtain ⟨n,x,H⟩ := play ht hg he hl hp t le_rfl
  let j : Fin m := ⟨0,by omega⟩
  obtain ⟨u,hu,eu⟩ := H.ready.2 j (mem_filter.mpr ⟨mem_univ _,Nat.zero_le _⟩) (Or.inl rfl)
  have hn : n+1 = (pool c (block m t)).card := by simpa using H.size
  have hn' : n < c.total := hn.le.trans (total c _)
  obtain ⟨e,s⟩ := force hg he hl le_rfl hp hn' H.hole H.ready.1 hu
    (by rw [eu,ite_eq_left rfl])
  let y := q γ ε t
  let ys := push y x
  have ev : v u.1 = -1 := by simp [v,site,eu,j]
  obtain ⟨a,ha⟩ := exists_optimal v c ys hn'
  refine ⟨n+1,ys,hn,hn',throughout.mpr ⟨s,H.strict⟩,⟨a,ha⟩,?_,?_⟩
  · intro b hb
    obtain ⟨l,hl',hul,h⟩ := H.hole.matchable u hu
    have ul : cost v ys l = 1 := by
      simpa [cost,ys,y,v,site,eu,j,Real.dist_eq] using h (fun y k ↦ dist y (v k.1))
    have upper : cost v ys b ≤ 1 := (hb.2 l hl').trans_eq ul
    have sub (r : Fin (n+1)) : (b r).1 ∈ block m t := by
      refine mem_filter.mpr ⟨mem_univ _,le_of_not_gt ?_⟩
      intro g
      have top : ∀ s, ys s ≤ q γ ε t := Fin.forall_fin_succ.mpr ⟨le_rfl,H.top⟩
      have l := far hg hl g
      have d : dist (ys r) (v (b r).1) ≤ 1 :=
        (point_le (h := fun y j ↦ dist y (v j)) (x := ys) (a := b)
          (fun _ _ ↦ dist_nonneg) r).trans upper
      rw [Real.dist_eq,abs_le] at d
      unfold v at d
      linarith [top r,positive hg hl t,d.1]
    obtain ⟨ub,sb⟩ := supported hb.1 hn sub
    have he' : insert u (used (run p x)) = pool c (block m t) := by
      have hs : insert u (used (run p x)) ⊆ pool c (block m t) :=
        insert_subset (mem_pool.mpr (by simp [block,eu,j])) H.active
      apply eq_of_subset_of_card_le hs
      rw [card_insert_of_notMem hu,used_card (hp.legal x hn'.le),hn]
    have w : W v ys (insert u (used (run p x))) = |v u.1| := work H.hole hu
    rw [ev,abs_neg,abs_one,he',← ub] at w
    exact ⟨upper.antisymm (w.ge.trans (W_le hb.1)),sb⟩
  change cost v (push y x) (run p (push y x)) = _
  rw [run_push,cost_push,e,ev,Real.dist_eq,abs_of_nonneg (by
    have : 0 ≤ y := positive hg hl t
    linarith),show cost v x (run p x) = _ from H.cost_eq]
  unfold y q z
  ring

private theorem collapse : Injective (fun i : Slot (units m) ↦ i.1) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ (e : j = k)
  subst k
  exact congrArg (Sigma.mk j) (Subsingleton.elim (α := Fin 1) i l)

private theorem slots {p : Policy ℝ (units m)} (h : Forced γ v p x) :
    SlotForced γ v p x := by
  induction x using Fin.consInduction with
  | elim0 => trivial
  | cons y x ih =>
    obtain ⟨hs,ht⟩ := throughout.mp h
    exact throughout.mpr ⟨fun i hi he ↦ hs i hi (fun e ↦ he (collapse e)),ih ht⟩

/-- Unit supplies give a strict comparison against every other free slot. -/
theorem unit_line (ht : t < m) (hg : 0 ≤ γ) (he : 0 < ε) (hl : ε < 1) :
    ∃ v : Fin m ↪ ℝ, ∀ p : Policy ℝ (units m), Minimizes γ v p →
      ∃ x : Fin (t+1) → ℝ, SlotForced γ v p x ∧
        (∃ a : Fin (t+1) → Slot (units m), Optimal v x a) ∧
        (∀ a : Fin (t+1) → Slot (units m), Optimal v x a →
          cost v x a = 1 ∧ support a = block m t) ∧
        cost v x (run p x) = 1 + 2 * (1-ε) * ∑ k ∈ range t, (2/(1+γ))^k := by
  let v := embedding m t hg hl
  have h := line (units m) ht hg he hl
  refine ⟨v,fun p hp ↦ ?_⟩
  obtain ⟨n,x,hn,_,hs,hx⟩ := h p hp
  have eq : n = t+1 := by
    rw [hn,← card_image_of_injective _ collapse,pool_sites,block_card ht]
  clear hn
  subst n
  exact ⟨x,slots hs,hx⟩

/-- Arbitrarily close to the sharp coefficient with OPT one, also at t = 0. -/
theorem line_sup (c : Supply m) (ht : t < m) (δ : ℝ) (hd : 0 < δ) :
    ∃ v : Fin m ↪ ℝ, ∀ p : Policy ℝ c, Minimizes 1 v p →
      ∃ (n : ℕ) (x : Fin n → ℝ) (a : Fin n → Slot c), n ≤ c.total ∧ Optimal v x a ∧
        cost v x a = 1 ∧ (support a).card = t+1 ∧ Forced 1 v p x ∧
        2*((t:ℝ)+1)-1-δ < cost v x (run p x) ∧ cost v x (run p x) ≤ 2*((t:ℝ)+1)-1 := by
  let ε := δ / (2*t+δ+1)
  have d : 0 < 2*(t:ℝ)+δ+1 := by positivity
  have e : 0 < ε := div_pos hd d
  have f : ε < 1 := (div_lt_one d).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) t)])
  let v := embedding m t zero_le_one f
  have h := line c ht zero_le_one e f
  refine ⟨v,fun p hp ↦ ?_⟩
  obtain ⟨n,x,_,hn,hs,⟨a,ha⟩,ho,g⟩ := h p hp
  obtain ⟨u,w⟩ := ho a ha
  refine ⟨n,x,a,hn,ha,u,by rw [w,block_card ht],hs,?_,?_⟩
  · norm_num at g
    have eq : ε * (2*t+δ+1) = δ := div_mul_cancel₀ _ d.ne'
    linarith [mul_pos e hd]
  have z := support_bound hp hn ha
  rw [w,u,block_card ht,Nat.cast_add,Nat.cast_one,mul_one] at z
  exact z

/-- A subunit control already at three unit sites. -/
theorem half_fails :
    ∃ v : Fin 3 ↪ ℝ, ∀ p : Policy ℝ (units 3), Minimizes (1/2) v p →
      ∃ (x : Fin 3 → ℝ) (a : Fin 3 → Slot (units 3)), Optimal v x a ∧
        cost v x a = 1 ∧ 5 * cost v x a < cost v x (run p x) := by
  obtain ⟨v,h⟩ := unit_line (m := 3) (t := 2) (by decide)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) < 1/1000) (by norm_num)
  refine ⟨v,fun p hp ↦ ?_⟩
  obtain ⟨x,_,⟨a,ha⟩,ho,g⟩ := h p hp
  exact ⟨x,a,ha,(ho a ha).1,by rw [g,(ho a ha).1]; norm_num [sum_range_succ]⟩

/-- Fixed slack gives exponential growth in active support for each subunit coefficient. -/
theorem exponential (c : Supply m) (ht : t+1 < m) (hg : 0 ≤ γ) (hu : γ < 1) :
    1 < 2/(1+γ) ∧ ∃ v : Fin m ↪ ℝ, ∀ p : Policy ℝ c, Minimizes γ v p →
      ∃ (n : ℕ) (x : Fin n → ℝ) (a : Fin n → Slot c), n ≤ c.total ∧ Optimal v x a ∧
        cost v x a = 1 ∧ (support a).card = t+2 ∧ Forced γ v p x ∧
        1 + (2/(1+γ))^t ≤ cost v x (run p x) := by
  have hl : (1:ℝ)/2 < 1 := by norm_num
  let v := embedding m (t+1) hg hl
  have h := line c ht hg (by norm_num) hl
  refine ⟨subunit hg hu,v,fun p hp ↦ ?_⟩
  obtain ⟨n,x,_,hn,hs,⟨a,ha⟩,ho,g⟩ := h p hp
  obtain ⟨u,w⟩ := ho a ha
  refine ⟨n,x,a,hn,ha,u,by rw [w,block_card ht],hs,?_⟩
  rw [g,show 2 * (1-(1:ℝ)/2) = 1 by norm_num,one_mul]
  exact add_le_add le_rfl (single_le_sum (f := fun k ↦ (2/(1+γ))^k)
    (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_self t)))

/-- Ratios for positive optima and strict site decisions throughout. -/
def ratios (c : Supply m) (s : ℕ) : Set ℝ :=
  {r | ∃ (v : Fin m ↪ ℝ) (p : Policy ℝ c) (n : ℕ) (x : Fin n → ℝ) (a : Fin n → Slot c),
    Minimizes 1 v p ∧ n ≤ c.total ∧ Optimal v x a ∧ 0 < cost v x a ∧
    (support a).card = s ∧ Forced 1 v p x ∧ r = cost v x (run p x) / cost v x a}

/-- The exact supremum, even after restricting to strict decisions. -/
theorem supremum (c : Supply m) {s : ℕ} (hs : 1 ≤ s) (hm : s ≤ m) :
    IsLUB (ratios c s) (2*(s:ℝ)-1) := by
  constructor
  · rintro _ ⟨v,p,n,x,a,hp,hn,ha,hc,eq,_,rfl⟩
    rw [← eq]
    exact (div_le_iff₀ hc).mpr (support_bound hp hn ha)
  intro b hb
  by_contra! h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have : NeZero m := ⟨by omega⟩
  push_cast at h
  obtain ⟨v,hv⟩ := line_sup c (show t < m from hm) _ (sub_pos.mpr h)
  obtain ⟨p,_,hp⟩ := exists_minimizing v c 1
  obtain ⟨n,x,a,hn,ha,e,u,f,g,_⟩ := hv p hp
  have mem : cost v x (run p x) ∈ ratios c (t+1) :=
    ⟨v,p,n,x,a,hp,hn,ha,by rw [e]; norm_num,u,f,by rw [e,div_one]⟩
  linarith [hb mem]

end OnlineTransportation.WFA.Line
