module

public import OnlineTransportation.SupportMemory
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.FinRange

/-!
# Free-set service on the same star as the state separation

`vacancy_bound` transports the biased ranking from distance rows to labelled slots.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Memory
open Function Finset

variable {d n : ℕ}

/-- Radius of a site, zero at the center. -/
def w (i : Fin (d+1)) : ℝ := if i = 0 then 0 else 1

theorem arms {i j : Fin (d+1)} (h : i ≠ j) :
    dist (sites i) (sites j) = w i + w j := by
  have e : 0 ≤ w i + w j := by unfold w; split_ifs <;> norm_num
  apply le_antisymm
  · apply (dist_pi_le_iff e).mpr
    intro k
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [sites,ray,w,Real.dist_eq] <;> split_ifs <;> norm_num
  cases i using Fin.cases with
  | zero =>
    obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm h)
    rw [← hj]
    apply le_trans _ (dist_le_pi_dist _ _ j)
    norm_num [w,sites,ray,Real.dist_eq]
  | succ i =>
    apply le_trans _ (dist_le_pi_dist _ _ i)
    cases j using Fin.cases with
    | zero => norm_num [w,sites,ray,Real.dist_eq]
    | succ j =>
      have ne : j ≠ i := fun e ↦ h (congrArg Fin.succ e.symm)
      norm_num [w,sites,ray,Real.dist_eq,ne]

/-- Distinct sites in the sup metric. -/
def embedding (d : ℕ) : Fin (d+1) ↪ Tree d :=
  ⟨sites,by
    intro i j e
    by_contra h
    have u := arms h
    rw [e,dist_self] at u
    unfold w at u
    split_ifs at u <;> grind⟩

/-- Center and leaves as a weighted star. -/
def model (d : ℕ) : Star (ambient (embedding d)) :=
  ⟨w,fun _ ↦ by unfold w; split <;> norm_num,fun _ _ h ↦ arms h⟩

/-- Forget the unique copy index. -/
abbrev leaves (a : Fin n → Slot (units (d+1))) :=
  List.ofFn (fun r ↦ (a r).1)

private abbrev rows (x : Fin n → Tree d) := List.ofFn (arrival (embedding d) ∘ x)

private theorem bill (x : Fin n → Tree d) (a : Fin n → Slot (units (d+1))) :
    OnlineTransportation.cost (rows x) (leaves a) = cost sites x a := by
  induction x using Fin.consInduction with
  | elim0 => simp [rows,leaves,OnlineTransportation.cost,empty_cost]
  | cons y x ih =>
    obtain ⟨i,A,rfl⟩ := Fin.exists_cons a
    rw [cost_push]
    simp only [rows,leaves,List.ofFn_succ,comp_apply,Fin.cons_zero,Fin.cons_succ,
      OnlineTransportation.cost]
    exact congrArg (_ + ·) (ih A)

/-- Biased ranking on the distance rows. -/
abbrev rank (d : ℕ) := (model d).rule.policy (units (d+1))

/-- The biased ranking with a zero arm at the center. -/
def vacancy (d : ℕ) : Policy (Tree d) (units (d+1)) :=
  fun _ _ a y ↦ ⟨rank d [] (leaves a) (arrival (embedding d) y),0,Nat.one_pos⟩

private theorem projection (x : Fin n → Tree d) :
    leaves (run (vacancy d) x) = OnlineTransportation.run (rank d) (rows x) := by
  induction x using Fin.consInduction with
  | elim0 => simp [leaves,rows,OnlineTransportation.run]
  | cons y x ih =>
    rw [run_push]
    simp only [leaves,rows,List.ofFn_succ,comp_apply,push,Fin.cons_zero,Fin.cons_succ,
      OnlineTransportation.run]
    rw [show OnlineTransportation.run (rank d) (List.ofFn (fun i ↦ arrival (embedding d) (x i))) =
      _ from ih.symm]
    rfl

private theorem fits {a : Fin n → Slot (units (d+1))} :
    (units (d+1)).Fits (leaves a) ↔ Injective a := by
  change (∀ j, (leaves a).count j ≤ 1) ↔ _
  rw [← List.nodup_iff_count_le_one,List.nodup_ofFn]
  constructor
  · exact fun h _ _ e ↦ h (congrArg Sigma.fst e)
  intro h i j e
  apply h
  have uniq (s : Slot (units (d+1))) : s = ⟨s.1,0,Nat.one_pos⟩ := by
    obtain ⟨z,t⟩ := s
    exact congrArg (Sigma.mk z) (Subsingleton.elim (α := Fin 1) t _)
  exact (uniq _).trans ((congrArg (fun z ↦ (⟨z,0,Nat.one_pos⟩ : Slot (units (d+1)))) e).trans
    (uniq _).symm)

private theorem vacancies (a : Fin n → Slot (units (d+1))) :
    (units (d+1)).free (leaves a) = (support a)ᶜ := by
  ext i
  rw [Supply.mem_free,mem_compl]
  change (leaves a).count i < 1 ↔ _
  rw [Nat.lt_one_iff,List.count_eq_zero]
  simp [leaves,support,used]

/-- The same input geometry admits the uniform factor with occupancy alone.
The comparison holds on the whole ambient space, hence also along its arms. -/
theorem vacancy_bound (d : ℕ) :
    Legal (vacancy d) ∧ Faithful (vacancy d) (fun _ _ ↦ ()) ∧
      ∀ n (x : Fin n → Tree d) (a : Fin n → Slot (units (d+1))), Injective a →
        cost sites x (run (vacancy d) x) ≤ target (d+1) * cost sites x a := by
  have g := (model d).competitive (units (d+1))
  refine ⟨?_,?_,?_⟩
  · intro n x hn
    rw [← fits,projection]
    exact g.1 _ (by simpa [rows] using hn)
  · intro n x y _ e _ z
    have h : support (run (vacancy d) x) = support (run (vacancy d) y) := by
      rw [support,support,e]
    let pick (F : Finset (Fin (d+1))) : Slot (units (d+1)) :=
      ⟨if g : F.Nonempty then (model d).rule.pick F g (arrival (embedding d) z) else 0,
        0,Nat.one_pos⟩
    exact congrArg pick ((vacancies _).trans ((congrArg (·ᶜ) h).trans (vacancies _).symm))
  intro n x a ha
  rw [← bill,← bill,projection]
  exact g.2 _ (by simpa [rows] using room ha) _ (by simp [rows,leaves]) (fits.mpr ha)

end OnlineTransportation.WFA.Memory
