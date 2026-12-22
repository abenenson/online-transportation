module

public import OnlineTransportation.Boundaries

/-!
# A two-site quantitative obstruction

`three_halves` quantifies both branches of `fee_support`.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Boundaries
open Function Finset

/-- A true singleton optimum with specified cost and a lower bound on the online charge. -/
def Loss (p : Policy ℝ pair) (n : ℕ) (u v : ℝ) :=
  n ≤ pair.total ∧ ∃ a : Fin n → Slot pair, Injective a ∧ (support a).card = 1 ∧
    (∀ b : Fin n → Slot pair, Injective b → charge a ≤ charge b) ∧
    charge a = u ∧ v ≤ charge (run p (repeated n))

private theorem integral {n} (a : Fin n → Slot pair) : ∃ k : ℕ, charge a = k := by
  refine ⟨(∑ r, if (a r).1 = 0 then 0 else 1) + if 0 ∈ support a then 2 else 0,?_⟩
  rw [formula]
  simp

private theorem increment {n} (p : Policy ℝ pair) (k : ℕ) (h : Lost p n)
    (upper : ∃ b : Fin n → Slot pair, Injective b ∧ charge b = k)
    (lower : ∀ b : Fin n → Slot pair, (k:ℝ) ≤ charge b) (hn : n ≤ pair.total) :
    Loss p n k (k+1) := by
  obtain ⟨a,ha,s,o,u⟩ := h
  obtain ⟨b,hb,e⟩ := upper
  have eq := ((o b hb).trans_eq e).antisymm (lower a)
  refine ⟨hn,a,ha,s,o,eq,?_⟩
  obtain ⟨t,g⟩ := integral (run p (repeated n))
  rw [eq,g] at u
  rw [g]
  exact_mod_cast (show k+1 ≤ t by exact_mod_cast u)

/-- Either twice optimum at the first stop or at least three halves at the third. -/
theorem three_halves (p : Policy ℝ pair) : Loss p 1 1 2 ∨ Loss p 3 2 3 := by
  rcases fee_support p with ⟨hn,h⟩|⟨hn,h⟩
  · left
    convert increment p 1 h ?_ ?_ hn using 1 <;> norm_num
    · let a : Fin 1 → Slot pair := fun _ ↦ ⟨1,⟨0,by decide⟩⟩
      exact ⟨a,injective_of_subsingleton _,by norm_num [formula,a,support,used]⟩
    intro b
    rcases low b with ⟨_,g⟩|⟨g,_⟩ <;> norm_num at * <;> linarith
  right
  convert increment p 2 h ?_ ?_ hn using 1 <;> norm_num
  · let a : Fin 3 → Slot pair := fun j ↦ ⟨0,j⟩
    have s : support a = {0} := by
      simp [support,used,a,image_image,Function.comp_def,image_const]
    exact ⟨a,by intro i j g; cases Sigma.mk.inj g |>.2; rfl,by rw [formula,s]; simp [a]⟩
  intro b
  rcases low b with ⟨_,g⟩|⟨g,_⟩ <;> norm_num at * <;> linarith

end OnlineTransportation.WFA.Boundaries
