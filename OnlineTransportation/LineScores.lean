module

public import OnlineTransportation.ActivePool
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Strict separation of candidate scores on the real line

Koutsoupias and Nanavati state exponential growth below weight one and linear loss
at weight one without proof in Proposition 1. Here we give a construction with
positive slack and an inactive tail. Absolute coordinate imbalance certifies work.
`work` evaluates each candidate image and `force` identifies the unique best site.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Line
open Function Finset

open Active
variable {m n t : ℕ} {c : Supply m} {x : Fin n → ℝ}
  {p : Policy ℝ c} {γ ε : ℝ} {v : Fin m → ℝ} {A : Finset (Slot c)}

/-- The geometric factor. -/
def z (γ : ℝ) := 2 / (1+γ)

/-- Positions of successive requests starting at zero. -/
def q (γ ε : ℝ) (k : ℕ) := (1-ε) * ∑ i ∈ range k, z γ ^ i

/-- Active indices from zero through t. -/
def block (m t : ℕ) := univ.filter fun j : Fin m ↦ j.val ≤ t

/-- Put the unused sites strictly beyond all active requests. -/
def site (t : ℕ) (γ ε : ℝ) (j : Fin m) :=
  if j.val = 0 then -1 else q γ ε j.val + if t < j.val then q γ ε t + 2 else 0

/-- Every alternative site has strictly worse score at the current arrival. -/
def Strict (γ : ℝ) (v : Fin m → ℝ) (p : Policy ℝ c) : Test ℝ :=
  fun {n} x y ↦ ∀ i ∉ used (run p x), (p n x (run p x) y).1 ≠ i.1 →
    score γ v x (used (run p x)) y (p n x (run p x) y) < score γ v x (used (run p x)) y i

theorem block_card (ht : t < m) : (block m t).card = t+1 := by
  rw [show block m t = Iic (⟨t,ht⟩ : Fin m) by ext; simp [block,Fin.le_def]]
  exact Fin.card_Iic _

theorem subunit (hg : 0 ≤ γ) (hl : γ < 1) : 1 < z γ :=
  (one_lt_div (by linarith : 0 < 1 + γ)).mpr (by linarith)

theorem increasing (hg : 0 ≤ γ) (hl : ε < 1) : StrictMono (q γ ε) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [q,q,sum_range_succ,mul_add]
  have u : 0 < z γ := by unfold z; positivity
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hl) (pow_pos u _))

@[simp] theorem q_zero : q γ ε 0 = 0 := by simp [q]

theorem positive (hg : 0 ≤ γ) (hl : ε < 1) (k : ℕ) : 0 ≤ q γ ε k := by
  simpa only [q_zero] using (increasing hg hl).monotone (Nat.zero_le k)

theorem recursion (hg : 0 ≤ γ) (k : ℕ) :
    (1+γ)*q γ ε (k+1) = 2*q γ ε k + (1+γ)*(1-ε) := by
  rw [q,geom_sum_succ,q]
  have u : (1+γ)*z γ = 2 := mul_div_cancel₀ _ (by linarith)
  linarith only [congrArg (fun r ↦ (1-ε) * (∑ i ∈ range k, z γ ^ i) * r) u]

theorem site_ge (hg : 0 ≤ γ) (hl : ε < 1) (j : Fin m) (h : j.val ≠ 0) :
    q γ ε j.val ≤ site t γ ε j := by
  rw [site,ite_eq_right h]
  split <;> linarith [positive hg hl t]

theorem ordered (t : ℕ) (hg : 0 ≤ γ) (hl : ε < 1) : StrictMono (site (m := m) t γ ε) := by
  intro i j h
  have g : i.val < j.val := h
  have e : j.val ≠ 0 := by omega
  by_cases z : i.val = 0
  · rw [site,ite_eq_left z]
    exact lt_of_lt_of_le (by linarith [positive hg hl j.val]) (site_ge hg hl j e)
  unfold site
  rw [ite_eq_right z,ite_eq_right e]
  split_ifs <;> first | omega | linarith [(increasing hg hl) g, positive hg hl t]

theorem far {i : Fin m} (hg : 0 ≤ γ) (hl : ε < 1) (h : t < i.val) :
    2 * q γ ε t + 1 < site t γ ε i := by
  rw [site,ite_eq_right (by omega : i.val ≠ 0),ite_eq_left h]
  linarith [increasing hg hl h]

theorem signed {a : Fin n → Slot c} (ha : Injective a) :
    |(∑ r, x r) - ∑ i ∈ used a, v i.1| ≤ cost v x a := by
  rw [used,sum_image ha.injOn,← sum_sub_distrib]
  simpa only [cost, Real.dist_eq] using
    abs_sum_le_sum_abs (fun r ↦ x r - v (a r).1) univ

/-- The prefix consists of the old labels and zero. -/
theorem work (h : Hole v 0 x A) {i : Slot c} (hi : i ∉ A) :
    W v x (insert i A) = |v i.1| := by
  obtain ⟨b,hb,hu,hf⟩ := h.matchable i hi
  obtain ⟨M,hM,hm,e⟩ := attain_W v x hb
  have d := signed (x := x) (v := v) hM
  have g : (∑ r, x r) = ∑ k ∈ A, v k.1 := by simpa using hf (fun y _ ↦ y)
  rw [hm,e,hu,g,sum_insert hi] at d
  have u := W_le (v := v) (x := x) hb
  rw [hu,cost,hf (fun y k ↦ dist y (v k.1))] at u
  apply le_antisymm
  · simpa [Real.dist_eq] using u
  simpa [sub_add_eq_sub_sub] using d

theorem home (hg : 0 ≤ γ) (hv : Injective v) (hp : Minimizes γ v p)
    (hn : n < c.total) (hx : ∀ r, x r = v (run p x r).1)
    {i : Slot c} (hi : i ∉ used (run p x)) :
    (p n x (run p x) (v i.1)).1 = i.1 ∧ Strict γ v p x (v i.1) := by
  let y := v i.1
  have h (k : Slot c) (hk : k ∉ used (run p x)) :
      dist y (v k.1) ≤ score γ v x (used (run p x)) y k := by
    obtain ⟨_,_,_,e⟩ := attain_W v (push y x) (inj_push.mpr ⟨hk,hp.legal x hn.le⟩)
    rw [used_push] at e
    exact le_add_of_nonneg_right (mul_nonneg hg (e ▸ cost_nonneg))
  have e : cost v x (run p x) = 0 :=
    sum_eq_zero fun r _ ↦ by rw [hx r,dist_self]
  have u := W_le (v := v) (x := push y x) (inj_push.mpr ⟨hi,hp.legal x hn.le⟩)
  rw [used_push,cost_push,e,show y = v i.1 from rfl,dist_self,add_zero] at u
  have g := (hp x hn y).2 i hi
  have d : score γ v x (used (run p x)) y (p n x (run p x) y) ≤ 0 := by
    apply g.trans
    rw [score,show y = v i.1 from rfl,dist_self,zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hg u
  have eq := hv (dist_le_zero.mp ((h _ (hp x hn y).1).trans d))
  refine ⟨eq.symm,fun k hk ne ↦ lt_of_le_of_lt d ?_⟩
  exact lt_of_lt_of_le (dist_pos.mpr (hv.ne (eq.symm ▸ ne))) (h k hk)

/-- The next distinct site wins strictly, including the final move to the leftmost site. -/
theorem next (hg : 0 ≤ γ) (he : 0 < ε) (hl : ε < 1) {k : ℕ} (hk : k ≤ t)
    {j : Fin m} (hj : j.val = if k = t then 0 else k+1)
    (i : Fin m) (hi : i.val = 0 ∨ k < i.val) (ne : j ≠ i) :
    let v := site (m := m) t γ ε
    dist (q γ ε k) (v j) + γ * |v j| < dist (q γ ε k) (v i) + γ * |v i| := by
  dsimp only
  have hq := positive hg hl k
  have g : j.val ≠ i.val := fun e ↦ ne (Fin.ext e)
  by_cases e : k = t
  · subst k
    rw [ite_eq_left rfl] at hj
    have u := far (i := i) hg hl (show t < i.val by omega)
    rw [site,ite_eq_left hj,Real.dist_eq,Real.dist_eq,abs_neg,abs_one,
      abs_of_nonneg (by linarith : 0 ≤ q γ ε t - -1),
      abs_of_neg (by linarith : q γ ε t - site t γ ε i < 0),
      abs_of_pos (by linarith : 0 < site t γ ε i)]
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ site t γ ε i by linarith) hg]
  rw [ite_eq_right e] at hj
  have a : site t γ ε j = q γ ε (k+1) := by simp [site,hj,show k < t by omega]
  have b := increasing hg hl (Nat.lt_succ_self k)
  rw [a,Real.dist_eq,abs_of_neg (sub_neg.mpr b),abs_of_nonneg (positive hg hl _)]
  rcases hi with z | z
  · rw [site,ite_eq_left z,Real.dist_eq,abs_neg,abs_one,abs_of_nonneg (by linarith)]
    linarith [recursion (ε := ε) hg k,mul_pos (show 0 < 1+γ by linarith) he]
  have l := lt_of_lt_of_le (increasing hg hl (show k+1 < i.val by omega))
    (site_ge (t := t) hg hl i (by omega))
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr (b.trans l)),
    abs_of_nonneg (hq.trans (b.trans l).le)]
  linarith [mul_le_mul_of_nonneg_left l.le hg]

/-- Strict separation of the chosen site throughout the unpadded part. -/
theorem force (hg : 0 ≤ γ) (he : 0 < ε) (hl : ε < 1) {k : ℕ} (hk : k ≤ t)
    (hp : Minimizes γ (site t γ ε) p) (hn : n < c.total)
    (h : Hole (site t γ ε) 0 (push (q γ ε k) x) (used (run p x)))
    (hf : ∀ i ∉ used (run p x), i.1.val = 0 ∨ k < i.1.val)
    {u : Slot c} (hu : u ∉ used (run p x))
    (hj : u.1.val = if k = t then 0 else k+1) :
    (p n x (run p x) (q γ ε k)).1 = u.1 ∧
      Strict γ (site t γ ε) p x (q γ ε k) := by
  let y := q γ ε k
  let v := site (m := m) t γ ε
  let A := used (run p x)
  let i := p n x (run p x) y
  have best := hp x hn y
  have cmp (b : Slot c) (hb : b ∉ A) (ne : u.1 ≠ b.1) :
      score γ v x A y u < score γ v x A y b := by
    rw [score,score,work h hu,work h hb]
    exact next hg he hl hk hj _ (hf b hb) ne
  have e : i.1 = u.1 := by
    by_contra g
    exact (cmp i best.1 (Ne.symm g)).not_ge (best.2 u hu)
  exact ⟨e,fun b hb ne ↦ lt_of_le_of_lt (best.2 u hu)
    (cmp b hb (fun g ↦ ne (e.trans g)))⟩

end OnlineTransportation.WFA.Line
