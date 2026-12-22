module

public import OnlineTransportation.FreeCycles
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases

/-!
# Biased rankings on weighted stars and triangles
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation
open Finset

variable {m : ℕ} {D : Sites m}

/-- A nonnegative arm for each site. A single arm may vanish. -/
structure Star (D : Sites m) where
  w : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ w i
  dist : ∀ i j, i ≠ j → D.d i j = w i + w j

namespace Star

variable (a : Star D)

/-- Minimize the scaled score, resolving ties by site label. -/
def rule : Rule D where
  pick F h x := leastBest F h fun i ↦ m * x.x i - ((m : ℝ) - 2) * a.w i
  mem F h x := (leastBest_spec F h fun i ↦ m * x.x i - ((m : ℝ) - 2) * a.w i).1

/-- Minimum available arm. The empty value is never queried. -/
def arm (F : Finset (Fin m)) := if h : F.Nonempty then a.w (leastBest F h a.w) else 0

/-- Residual charge after telescoping arm differences. -/
def residual (F : Finset (Fin m)) (i j : Fin m) : ℝ :=
  if i = j then 0 else if j ∈ F then -((m : ℝ) - 1) * a.w j else a.arm F

/-- Ordered charge for the biased ranking. -/
def charge : Charge m := fun F i j ↦ a.w j - a.w i + 2 * a.residual F i j

theorem arm_le {F : Finset (Fin m)} {i} (hi : i ∈ F) : a.arm F ≤ a.w i := by
  have hn : F.Nonempty := ⟨i, hi⟩
  rw [arm, dite_eq_left hn]
  exact (leastBest_spec _ hn _).2 i hi

theorem arm_nonneg (F : Finset (Fin m)) : 0 ≤ a.arm F := by
  unfold arm
  split
  · exact a.nonneg _
  · exact le_rfl

variable [NeZero m]

private theorem size : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)

theorem decreasing : Decreasing a.charge := by
  intro s u hs i hi j
  have h0 := mul_nonneg (sub_nonneg.mpr (size (m := m))) (a.nonneg j)
  simp only [charge, residual]
  by_cases he : i = j
  · simp [he]
  by_cases hj : j ∈ s
  · simp [he, hj, hs hj]
  by_cases hu : j ∈ u
  · simp only [he, hu, hj, ↓reduceIte]
    linarith [a.arm_nonneg s]
  have hn : s.Nonempty := ⟨i, hi⟩
  have hle := a.arm_le (hs (leastBest_spec _ hn a.w).1)
  simp only [he, hu, hj, ↓reduceIte]
  rw [show a.arm s = _ from dite_eq_left hn]
  linarith

theorem covers : Covers a.charge a.rule (target m) := by
  intro F h x j
  let i := a.rule.pick F h x
  have best : ∀ k ∈ F, m * x.x i - ((m : ℝ) - 2) * a.w i ≤
      m * x.x k - ((m : ℝ) - 2) * a.w k :=
    (leastBest_spec F h fun k ↦ m * x.x k - ((m : ℝ) - 2) * a.w k).2
  change x.x i - target m * x.x j ≤ a.charge F i j
  have hm := sub_nonneg.mpr (size (m := m))
  by_cases he : i = j
  · subst j
    simp only [charge, residual, ↓reduceIte, target]
    linarith [mul_nonneg hm (x.nonneg i)]
  have hl := x.lower i j
  rw [a.dist _ _ he] at hl
  have hs := mul_le_mul_of_nonneg_left hl hm
  simp only [charge, residual, he, ↓reduceIte, target]
  by_cases hj : j ∈ F
  · rw [ite_eq_left hj]
    linarith [best j hj]
  let k := leastBest F h a.w
  have hk : k ∈ F := (leastBest_spec F h a.w).1
  have hu := x.upper k j
  rw [a.dist _ _ (show j ≠ k from fun eq ↦ hj (eq ▸ hk))] at hu
  rw [ite_eq_right hj, arm, dite_eq_left h]
  change _ ≤ a.w j - a.w i + 2 * a.w k
  linarith [best k hk, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- The last non-loop head is still available for every non-loop. Its outgoing
edge pays for all residuals at once, even when the permutation has several orbits. -/
theorem ordered : Ordered a.charge := by
  intro s p t hp _
  unfold charge
  rw [sum_add_distrib, sum_sub_distrib, perm_sum hp, sub_self, zero_add, ← mul_sum]
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  let u := s.filter fun i ↦ i ≠ p i
  by_cases hn : u.Nonempty
  · obtain ⟨v, hv, hlast⟩ := u.exists_max_image t hn
    obtain ⟨hvs, hne⟩ := mem_filter.mp hv
    obtain ⟨k, hk, he⟩ := mem_image.mp (show v ∈ s.image p by rw [hp]; exact hvs)
    have hkv : k ≠ p k := fun h ↦ hne (by have : k = v := h.trans he; grind)
    have hku : k ∈ u := mem_filter.mpr ⟨hk, hkv⟩
    have hpaid : p k ∈ future s t k := he.symm ▸ mem_filter.mpr ⟨hvs, hlast _ hku⟩
    calc
      _ ≤ ∑ i ∈ s, (a.w v - if i = k then m * a.w v else 0) := by
        apply sum_le_sum
        intro i hi
        by_cases hik : i = k
        · subst i
          rw [residual, ite_eq_right hkv, ite_eq_left hpaid, he, ite_eq_left rfl]
          exact le_of_eq (by ring)
        rw [ite_eq_right hik, sub_zero, residual]
        split
        · exact a.nonneg _
        next h =>
          split
          · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sub_nonneg.mpr size)) (a.nonneg _)) (a.nonneg v)
          exact a.arm_le (mem_filter.mpr ⟨hvs, hlast i (mem_filter.mpr ⟨hi, h⟩)⟩)
      _ ≤ 0 := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', ite_eq_left hk]
        apply sub_nonpos.mpr
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast
          (show s.card ≤ m by simpa using s.card_le_univ)) (a.nonneg v)
  apply sum_nonpos
  intro i hi
  have he : i = p i := Classical.byContradiction fun h ↦ hn ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
  rw [residual, ite_eq_left he]

/-- Strict guarantee for biased ranking on arbitrary weighted stars. -/
theorem competitive (c : Supply m) : Competitive c (a.rule.policy c) (target m) :=
  certified c a.ordered a.decreasing a.covers

end Star

/-- Half the perimeter minus the opposite side gives each arm. -/
def triangle (D : Sites 3) : Star D where
  w i := if i = 0 then (D.d 0 1 + D.d 0 2 - D.d 1 2) / 2
    else if i = 1 then (D.d 0 1 + D.d 1 2 - D.d 0 2) / 2
    else (D.d 0 2 + D.d 1 2 - D.d 0 1) / 2
  nonneg i := by
    have h0 := D.tri 1 0 2
    have h2 := D.tri 0 2 1
    rw [D.symm 1 0] at h0
    rw [D.symm 2 1] at h2
    split
    · linarith
    split <;> linarith [D.tri 0 1 2]
  dist i j h := by
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals norm_num; linarith [D.symm 0 1, D.symm 0 2, D.symm 1 2]

/-- Every three-site metric, including degenerate triangles. -/
theorem three_sites (D : Sites 3) (c : Supply 3) :
    Competitive c ((triangle D).rule.policy c) 5 := by
  convert (triangle D).competitive c using 1
  norm_num [target]

/-! ## A family lower bound

The classical unit-capacity center adversary for online metric matching. Each new request
after the first names the site just taken. This construction works against arbitrary
deterministic histories and does not claim sharpness for each fixed metric.
-/

/-- The metric of the leaves of a unit-arm star. -/
def uniform (m : ℕ) : Sites m where
  d i j := if i = j then 0 else 2
  self _ := by simp
  symm i j := by simp [eq_comm]
  pos _ _ h := by norm_num [h]
  tri i j k := by split_ifs <;> norm_num; grind

/-- The equal-arm representation of the lower-bound instance. -/
def unitStar (m : ℕ) : Star (uniform m) where
  w _ := 1
  nonneg _ := zero_le_one
  dist _ _ h := by norm_num [uniform, h]

/-- An ambient point one unit from every site. -/
def center (m : ℕ) : Request (uniform m) where
  x _ := 1
  nonneg _ := zero_le_one
  upper i j := le_add_of_nonneg_right ((uniform m).nonneg j i)
  lower i j := by simp only [uniform]; split <;> norm_num

/-- Unit capacities suffice for family sharpness. -/
def units (m : ℕ) : Supply m := ⟨fun _ ↦ 1, fun _ ↦ Nat.one_pos⟩

@[simp] theorem units_total (m : ℕ) : (units m).total = m := by simp [Supply.total, units]

private theorem chase (p : Policy (uniform m)) (h : Legal (units m) p)
    (n : ℕ) (hn : n < m) :
    ∃ (xs : List (Request (uniform m))) (i : Fin m) (a : List (Fin m)),
      xs.length = n + 1 ∧ run p xs = i :: a ∧
      cost xs (run p xs) = 1 + 2 * n ∧ ∀ j, cost xs (a ++ [j]) = 1 := by
  induction n with
  | zero =>
    exact ⟨[center m], p [] [] (center m), [], rfl, rfl, by simp [run, cost, center],
      fun _ ↦ by simp [cost, center]⟩
  | succ n ih =>
    obtain ⟨xs, i, a, hl, he, hc, ho⟩ := ih (by omega)
    let x := (uniform m).row i
    let j := p xs (run p xs) x
    have hf := h (x :: xs) (by simp [hl]; omega) i
    have hd : i ≠ j := by
      intro hij
      rw [run, show p xs (run p xs) x = j from rfl, ← hij, he] at hf
      simp [units] at hf
    refine ⟨x :: xs, j, i :: a, by simp [hl], ?_, ?_, ?_⟩
    · exact congrArg (j :: ·) he
    · rw [run, cost, hc, show x.x j = 2 from ite_eq_right hd]
      push_cast
      ring
    · intro k
      rw [List.cons_append, cost, ho, show x.x i = 0 from (uniform m).self i, zero_add]

/-- Against any deterministic legal policy the center chase costs exactly the target
and admits a feasible assignment costing one. -/
theorem center_chase [NeZero m] (p : Policy (uniform m)) (h : Legal (units m) p) :
    ∃ (xs : List (Request (uniform m))) (a : List (Fin m)),
      xs.length = m ∧ a.length = m ∧ (units m).Fits a ∧
      cost xs (run p xs) = target m ∧ cost xs a = 1 := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨xs, i, a, hl, he, hc, ho⟩ := chase p h (m - 1) (by omega)
  have hlen : xs.length = m := by omega
  have ha : (i :: a).length = m := by rw [← he, run_length, hlen]
  refine ⟨xs, a ++ [i], hlen, by simpa using ha, ?_, ?_, ho i⟩
  · intro k
    have hf := h xs (by simp [hlen]) k
    rw [he] at hf
    simpa [List.count_cons, add_comm] using hf
  rw [hc, target, Nat.cast_sub hm]
  norm_num
  ring

/-- No smaller strict factor works uniformly, even on the unit-arm family. -/
theorem uniform_lower [NeZero m] {p : Policy (uniform m)} {R : ℝ}
    (h : Competitive (units m) p R) : target m ≤ R := by
  obtain ⟨xs, a, hx, ha, hf, hc, ho⟩ := center_chase p h.1
  simpa [hc, ho] using h.2 xs (by simp [hx]) a (ha.trans hx.symm) hf

end OnlineTransportation
