module

public import OnlineTransportation.CapacityValue
public import OnlineTransportation.SupportMemory
public import OnlineTransportation.UltraSharp
public import OnlineTransportation.LineWitness

/-!
# Boundary checks for support-sensitive statements

Opening fees defeat exactness for one-site optimal support. A site-only
ultrametric still permits the ordinary star hub as a request.
`fee_support` and `site_only` give the two failures. `memory_exists` supplies a policy.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Boundaries
open Function Finset

open Priced Active Active.Point

/-- Three copies at each end of a unit segment. -/
def pair : Supply 2 := ⟨fun _ ↦ 3,fun _ ↦ by decide⟩

/-- The near site charges two once. -/
def fees : Fees 2 := ⟨fun i ↦ if i = 0 then 2 else 0,fun _ ↦ by split <;> norm_num⟩

/-- Near and far positions. -/
def pos (i : Fin 2) : ℝ := if i = 0 then 0 else 1

/-- Repeated requests at the expensive location. -/
def repeated (n : ℕ) : Fin n → ℝ := fun _ ↦ 0

/-- Real bill with the fee. -/
def charge {n} (a : Fin n → Slot pair) :=
  totalBill (metric pos pair) fees (repeated n) a

/-- Strict failure against some true optimum of support one. -/
def Lost (p : Policy ℝ pair) (n : ℕ) :=
  ∃ a : Fin n → Slot pair, Injective a ∧ (support a).card = 1 ∧
    (∀ b : Fin n → Slot pair, Injective b → charge a ≤ charge b) ∧
    charge a < charge (run p (repeated n))

theorem formula {n} (a : Fin n → Slot pair) :
    charge a = (∑ r, if (a r).1 = 0 then (0:ℝ) else 1) +
      if 0 ∈ support a then 2 else 0 := by
  rw [charge,totalBill,(metric_bill pos pair _).1,paid]
  simp only [fees,sum_ite_eq',cost,repeated]
  congr 1
  apply sum_congr rfl
  intro r _
  by_cases h : (a r).1 = 0 <;> norm_num [pos,h,Real.dist_eq]

/-- Either no fee is paid, or any trip to the far site adds at least one. -/
theorem low {n} (a : Fin n → Slot pair) :
    (0 ∉ support a ∧ charge a = n) ∨
    (2 ≤ charge a ∧ ∀ r, (a r).1 ≠ 0 → 3 ≤ charge a) := by
  rw [formula]
  split
  next h =>
    right
    have u (r : Fin n) (_ : r ∈ univ) : 0 ≤ if (a r).1 = 0 then (0:ℝ) else 1 := by
      split <;> norm_num
    refine ⟨le_add_of_nonneg_left (sum_nonneg u),fun r hr ↦ ?_⟩
    have l := single_le_sum u (mem_univ r)
    rw [ite_eq_right hr] at l
    linarith
  next h =>
    left
    have g (r) : (a r).1 ≠ 0 := fun e ↦ h
      (mem_image.mpr ⟨a r,mem_used.mpr ⟨r,rfl⟩,e⟩)
    exact ⟨h,by simp [g]⟩

/-- No legal policy is exact at both prefixes, although each has an
optimum using just one site. -/
theorem fee_support (p : Policy ℝ pair) :
    (1 ≤ pair.total ∧ Lost p 1) ∨ (3 ≤ pair.total ∧ Lost p 3) := by
  have h1 : 1 ≤ pair.total := by simp [pair,Supply.total]
  have h3 : 3 ≤ pair.total := by simp [pair,Supply.total]
  by_cases h : (run p (repeated 1) 0).1 = 0
  · left
    let a : Fin 1 → Slot pair := fun _ ↦ ⟨1,⟨0,by decide⟩⟩
    have s : support a = {1} := by simp [support,used,a]
    have e : charge a = 1 := by norm_num [formula,a,support,used]
    refine ⟨h1,a,injective_of_subsingleton _,by simp [s],?_,?_⟩
    · intro b _
      rw [e]
      rcases low b with ⟨_,g⟩|⟨g,_⟩ <;> norm_num at g <;> linarith
    have hf : 0 ∈ support (run p (repeated 1)) :=
      mem_image.mpr ⟨_,mem_used.mpr ⟨0,rfl⟩,h⟩
    have u := (low (run p (repeated 1))).resolve_left (fun g ↦ g.1 hf)
    rw [e]
    linarith [u.1]
  right
  let a : Fin 3 → Slot pair := fun j ↦ ⟨0,j⟩
  have s : support a = {0} := by
    simp [support,used,a,image_image,Function.comp_def,image_const]
  have e : charge a = 2 := by rw [formula,s]; simp [a]
  refine ⟨h3,a,by intro i j g; cases Sigma.mk.inj g |>.2; rfl,by simp [s],?_,?_⟩
  · intro b _
    rw [e]
    rcases low b with ⟨_,g⟩|⟨g,_⟩ <;> norm_num at g <;> linarith
  have u : (run p (repeated 3) 2).1 ≠ 0 := h
  rw [e]
  rcases low (run p (repeated 3)) with ⟨_,g⟩|⟨_,g⟩
  · rw [g]; norm_num
  linarith [g 2 u]

/-- Ultrametric sites alone do not ensure the ambient bound. -/
theorem site_only (p : Policy (Radial (univ : Finset (Fin 2))) (units 2))
    (hp : Minimizes 1 leaf p) :
    (∀ i j k : Fin 2, dist (leaf i : Radial univ) (leaf k) ≤
      max (dist (leaf i : Radial univ) (leaf j)) (dist (leaf j : Radial univ) (leaf k))) ∧
    ∃ (n : ℕ) (x : Fin n → Radial (univ : Finset (Fin 2))) (a : Fin n → Slot (units 2)),
      n ≤ (units 2).total ∧ Optimal leaf x a ∧
      (support a).card * cost leaf x a < cost leaf x (run p x) := by
  constructor
  · intro i j k
    have h : i = k ∨ i = j ∨ j = k := by omega
    rcases h with rfl|rfl|rfl
    · rw [dist_self]
      exact dist_nonneg.trans (le_max_left _ _)
    · exact le_max_right _ _
    exact le_max_left _ _
  obtain ⟨n,x,_,hn,_,⟨a,ha⟩,u,h⟩ := star _ _ univ_nonempty p hp
  refine ⟨n,x,a,hn,ha,?_⟩
  change _ < pay (fun y j ↦ dist y (leaf j)) x (run p x)
  rw [h,show cost leaf x a = 1 from (u a ha).1,(u a ha).2]
  norm_num

/-- The class receiving the state lower bound is nonempty. -/
theorem memory_exists (d : ℕ) :
    ∃ p : Policy (Memory.Tree d) (units (d+1)), Memory.Good p := by
  obtain ⟨p,h,hp⟩ := exists_minimizing Memory.sites (units (d+1)) 1
  exact ⟨p,h,fun _ hn _ ha ↦ support_bound hp hn ha⟩

end OnlineTransportation.WFA.Boundaries
