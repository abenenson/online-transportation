module

public import OnlineTransportation.MatchingBound
public import OnlineTransportation.Star
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# States distinguishable after a single request

The rays are unit vectors with one positive and all other coordinates negative.
`memory` separates internal states for the support guarantee.
`memory_on_star` needs legality and the guarantee only along the arms.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Memory
open Function Finset

variable {d : ℕ}

/-- Ambient space containing the star. -/
abbrev Tree (d : ℕ) := Fin d → ℝ

/-- One ray per leaf. -/
def ray (i : Fin d) (t : ℝ) : Tree d := fun k ↦ if i = k then t else -t

/-- The center and the leaves. -/
def sites : Fin (d+1) → Tree d := Fin.cons 0 fun i ↦ ray i 1

/-- A state summary of a request prefix. -/
abbrev State (X σ : Type*) := ∀ n, (Fin n → X) → σ

/-- Equal states and occupancy suffice for every next decision. -/
def Faithful {X σ : Type*} {m : ℕ} {c : Supply m} (p : Policy X c) (S : State X σ) :=
  ∀ n (x y : Fin n → X), n < c.total → used (run p x) = used (run p y) →
    S n x = S n y → ∀ z, p n x (run p x) z = p n y (run p y) z

/-- The support-sensitive property for arbitrary policies. -/
def Good (p : Policy (Tree d) (units (d+1))) :=
  Legal p ∧ ∀ {n} (x : Fin n → Tree d), n ≤ (units (d+1)).total →
    ∀ a : Fin n → Slot (units (d+1)), Optimal sites x a → cost sites x (run p x) ≤
      (2 * (support a).card - 1 : ℝ) * cost sites x a

/-- The center and the closed unit arms, embedded isometrically in the sup metric. -/
def OnStar (y : Tree d) := y = 0 ∨ ∃ i : Fin d, ∃ t ∈ Set.Icc (0:ℝ) 1, y = ray i t

/-- Only decisions on star inputs need to be determined by the stored state. -/
def StarFaithful {σ : Type*} (p : Policy (Tree d) (units (d+1))) (S : State (Tree d) σ) :=
  ∀ n (x y : Fin n → Tree d), (∀ r, OnStar (x r)) → (∀ r, OnStar (y r)) →
    n < (units (d+1)).total → used (run p x) = used (run p y) →
    S n x = S n y → ∀ z, OnStar z → p n x (run p x) z = p n y (run p y) z

theorem Faithful.star {σ : Type*} {p : Policy (Tree d) (units (d+1))} {S : State (Tree d) σ}
    (hf : Faithful p S) : StarFaithful p S :=
  fun n x y _ _ hn he hs z _ ↦ hf n x y hn he hs z

/-- It suffices to be legal and competitive on star requests alone. -/
def StarGood (p : Policy (Tree d) (units (d+1))) :=
  ∀ {n} (x : Fin n → Tree d), n ≤ (units (d+1)).total → (∀ r, OnStar (x r)) →
    Injective (run p x) ∧ ∀ a : Fin n → Slot (units (d+1)), Optimal sites x a →
      cost sites x (run p x) ≤ (2 * (support a).card - 1 : ℝ) * cost sites x a

private abbrev U (d : ℕ) := units (d+1)

private def slot (j : Fin (d+1)) : Slot (U d) := ⟨j, ⟨0, Nat.one_pos⟩⟩

private theorem unique (i : Slot (U d)) : i = slot i.1 := by
  obtain ⟨j, k⟩ := i
  exact congrArg (Sigma.mk j) (Subsingleton.elim (α := Fin 1) k _)

private theorem bound {p : Policy (Tree d) (U d)} (hp : StarGood p)
    {n : ℕ} (x : Fin (n+1) → Tree d) (hx : ∀ r, OnStar (x r))
    (a : Fin (n+1) → Slot (U d)) (ha : Injective a) :
    cost sites x (run p x) ≤ (2 * (n:ℝ) + 1) * cost sites x a := by
  obtain ⟨b,hb⟩ := exists_optimal sites _ x (room ha)
  have h : (support b).card ≤ n+1 := card_image_le.trans_eq (used_card hb.1)
  have e : ((support b).card : ℝ) ≤ n + 1 := by exact_mod_cast h
  exact ((hp x (room ha) hx).2 b hb).trans (mul_le_mul (by linarith) (hb.2 a ha)
    cost_nonneg (by positivity))

private abbrev start (b : Fin d) := push (ray b (2/5)) Fin.elim0

private theorem start_ok (b : Fin d) : ∀ r, OnStar (start b r) :=
  Fin.forall_fin_succ.mpr ⟨Or.inr ⟨b,2/5,by constructor <;> norm_num,rfl⟩,fun i ↦ i.elim0⟩

private theorem first {p : Policy (Tree d) (U d)} (hp : StarGood p) (b : Fin d) :
    run p (start b) = push (slot 0) Fin.elim0 := by
  have h := bound hp (start b) (start_ok b)
    (push (slot 0) Fin.elim0) (by intro i j _; exact Fin.ext (by omega))
  obtain ⟨i, f, he⟩ := Fin.exists_cons (run p (start b))
  have ef : f = Fin.elim0 := funext fun r ↦ r.elim0
  change run p (start b) = push i f at he
  rw [he, ef]
  rw [he, start, cost_push, cost_push, empty_cost, empty_cost] at h
  have u : dist (ray b (2/5)) (sites (slot 0 : Slot (U d)).1) ≤ 2/5 := by
    apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 2/5)).mpr
    intro j
    simp [ray, sites, slot, Real.dist_eq]
    split <;> norm_num
  rw [unique i]
  suffices i.1 = 0 by rw [this]
  by_contra hn
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hn
  have l := dist_le_pi_dist (ray b (2/5)) (sites i.1) k
  rw [← hk] at l h
  simp only [sites, Fin.cons_succ, ray, Real.dist_eq, ite_true] at l
  norm_num [sites] at h u
  split at l <;> norm_num at l <;> linarith

private theorem second {p : Policy (Tree d) (U d)} (hp : StarGood p) (b : Fin d) :
    p 1 (start b) (run p (start b)) 0 = slot b.succ := by
  let x := start b
  let i := p 1 x (run p x) 0
  have hx : ∀ r, OnStar (push 0 x r) := Fin.forall_fin_succ.mpr ⟨Or.inl rfl,start_ok b⟩
  have htwo := (hp (push 0 x) (by simpa [units, Supply.total] using
    (show 2 ≤ d+1 by have := b.isLt; omega)) hx).1
  rw [run_push, inj_push] at htwo
  have hi := htwo.1
  change i ∉ used (run p x) at hi
  rw [first hp b, used_push, mem_insert, not_or] at hi
  have hn : i.1 ≠ 0 := fun e ↦ hi.1 ((unique i).trans (congrArg slot e))
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hn
  have ei : i = slot k.succ := (unique i).trans (congrArg slot hk.symm)
  change i = _
  rw [ei]
  by_contra ne
  let y := ray k 1
  let xs := push y (push 0 x)
  let a := push (slot k.succ) (push (slot 0) (push (slot b.succ) Fin.elim0))
  have ha : Injective a := by
    have h : k ≠ b := by rintro rfl; exact ne rfl
    simp only [a, inj_push, used_push]
    simp [slot, h, used, injective_of_subsingleton, Ne.symm (Fin.succ_ne_zero b)]
  have hs : ∀ r, OnStar (xs r) :=
    Fin.forall_fin_succ.mpr ⟨Or.inr ⟨k,1,by constructor <;> norm_num,rfl⟩,hx⟩
  have h := bound hp xs hs a ha
  have hthree := (hp xs (room ha) hs).1
  let u := p 2 (push 0 x) (run p (push 0 x)) y
  rw [show xs = push y (push 0 x) from rfl, run_push, inj_push] at hthree
  have hu : u ∉ used (run p (push 0 x)) := hthree.1
  have eq : run p (push 0 x) = push (slot k.succ) (push (slot 0) Fin.elim0) := by
    rw [run_push, show p 1 x (run p x) 0 = _ from ei, first hp b]
  rw [eq, used_push, used_push, mem_insert, not_or, mem_insert, not_or] at hu
  obtain ⟨l, hl⟩ := Fin.exists_succ_eq_of_ne_zero
    (show u.1 ≠ 0 from fun e ↦ hu.2.1 ((unique u).trans (congrArg slot e)))
  have neq : k ≠ l := by
    rintro rfl
    exact hu.1 ((unique u).trans (congrArg slot hl.symm))
  have lo : 2 ≤ dist y (sites u.1) := by
    apply le_trans _ (dist_le_pi_dist _ _ k)
    rw [← hl]
    norm_num [sites, y, ray, Real.dist_eq, Ne.symm neq]
  have l1 : 1 ≤ dist (0 : Tree d) (sites (slot k.succ).1) := by
    apply le_trans _ (dist_le_pi_dist _ _ k)
    norm_num [sites, slot, ray, Real.dist_eq]
  have l2 : 2/5 ≤ dist (ray b (2/5)) (sites (slot 0 : Slot (U d)).1) := by
    apply le_trans _ (dist_le_pi_dist _ _ b)
    norm_num [sites, slot, ray, Real.dist_eq]
  have up : dist (ray b (2/5)) (sites (slot b.succ).1) ≤ 3/5 := by
    apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 3/5)).mpr
    intro j
    simp [sites, slot, ray, Real.dist_eq]
    split <;> norm_num
  have er : run p xs = push u (push (slot k.succ) (push (slot 0) Fin.elim0)) := by
    rw [← eq]; exact run_push _ _ _
  rw [er] at h
  simp only [xs, a, x, start, cost_push, empty_cost] at h
  rw [show sites (slot k.succ).1 = y from rfl,
    show sites (slot 0 : Slot (U d)).1 = 0 from rfl, dist_self, dist_self] at h
  change 1 ≤ dist (0 : Tree d) y at l1
  change 2/5 ≤ dist (ray b (2/5)) 0 at l2
  linarith

/-- All leaves are separated by the same continuation at identical occupancy. -/
theorem memory_on_star (hd : 1 ≤ d) (p : Policy (Tree d) (units (d+1))) (hp : StarGood p)
    {σ : Type*} (S : State (Tree d) σ) (hf : StarFaithful p S) :
    ∃ H : Fin d → Fin 1 → Tree d,
      (∀ b, used (run p (H b)) = {⟨0, ⟨0, Nat.one_pos⟩⟩}) ∧
      Injective (fun b ↦ S 1 (H b)) ∧
      Injective (fun b ↦ p 1 (H b) (run p (H b)) 0) := by
  have h : Injective (fun b ↦ p 1 (start b) (run p (start b)) 0) := by
    intro i j e
    simp only [second hp] at e
    exact Fin.succ_injective _ (congrArg Sigma.fst e)
  refine ⟨start, fun b ↦ ?_,
    fun i j e ↦ h (hf 1 _ _ (start_ok i) (start_ok j) ?_ ?_ e 0 (Or.inl rfl)), h⟩
  · rw [first hp, used_push]
    simp [used, slot]
  · simpa [Supply.total, units] using (show 0 < d from hd)
  · rw [first hp, first hp]

/-- The same separation for policies on the whole ambient space. -/
theorem memory (hd : 1 ≤ d) (p : Policy (Tree d) (units (d+1))) (hp : Good p)
    {σ : Type*} (S : State (Tree d) σ) (hf : Faithful p S) :
    ∃ H : Fin d → Fin 1 → Tree d,
      (∀ b, used (run p (H b)) = {⟨0, ⟨0, Nat.one_pos⟩⟩}) ∧
      Injective (fun b ↦ S 1 (H b)) ∧
      Injective (fun b ↦ p 1 (H b) (run p (H b)) 0) :=
  memory_on_star hd p (fun x hn _ ↦ ⟨hp.1 x hn,hp.2 x hn⟩) S hf.star

/-- No vacancy-only policy attains the support guarantee even on the two arms. -/
theorem three_on_star (p : Policy (Tree 2) (units 3)) (hp : StarGood p) :
    ¬ Faithful p (fun _ _ ↦ ()) := by
  intro h
  obtain ⟨_, _, e, _⟩ := memory_on_star (d := 2) (by decide) p hp _ h.star
  exact (show (0 : Fin 2) ≠ 1 by decide) (e rfl)

/-- In particular, the occupied set alone fails on three sites. -/
theorem three (p : Policy (Tree 2) (units 3)) (hp : Good p) :
    ¬ Faithful p (fun _ _ ↦ ()) := by
  exact three_on_star p (fun x hn _ ↦ ⟨hp.1 x hn,hp.2 x hn⟩)

end OnlineTransportation.WFA.Memory
