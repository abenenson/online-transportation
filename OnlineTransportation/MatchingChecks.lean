module

public import OnlineTransportation.ResidualMachine
public import OnlineTransportation.MatchingStar

/-!
# Boundary checks for the matching rule

The tests include a negative arc in an optimal auxiliary state and a negative cycle
after losing optimality. They also reject a nonminimizing first move and a smaller
uniform factor, and check the degeneracy of the scaled coefficient at one site.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Checks
open Function StarPoint Residual

/-- Unit supply at two sites. -/
def c : Supply 2 := ⟨fun _ ↦ 1, fun _ ↦ Nat.one_pos⟩

/-- The unique label at each site. -/
def label (i : Fin 2) : Slot c := ⟨i, 0, Nat.one_pos⟩

private theorem singleton_work (i j : Fin 2) :
    W leaf (fun _ : Fin 1 ↦ leaf i) {label j} = dist (leaf i) (leaf j) := by
  let a := fun _ : Fin 1 ↦ label j
  obtain ⟨M, _, hu, hc⟩ := attain_W leaf (fun _ : Fin 1 ↦ leaf i)
    (injective_of_subsingleton a)
  have h : used a = {label j} := by simp [a, used]
  rw [h] at hu hc
  have he : M 0 = label j := by
    have hmem : M 0 ∈ used M := mem_used.mpr ⟨0, rfl⟩
    simpa [hu] using hmem
  rw [← hc]
  simp [cost, he, label]

/-- The nearest label strictly improves both terms on the first home request. -/
theorem wrong_first :
    ¬Best 1 leaf (Fin.elim0 : Fin 0 → StarPoint 2) ∅ (leaf 0) (label 1) := by
  intro h
  have e := h.2 (label 0) (by simp)
  have hx : push (leaf 0) Fin.elim0 = (fun _ : Fin 1 ↦ leaf (0 : Fin 2)) :=
    funext fun i ↦ by rw [show i = 0 by omega]; rfl
  rw [score, score, hx, Finset.insert_empty, Finset.insert_empty, singleton_work,
    singleton_work] at e
  change dist (leaf (0 : Fin 2)) (leaf 1) + _ ≤ dist (leaf 0) (leaf 0) + _ at e
  norm_num [apart (show (0 : Fin 2) ≠ 1 by decide)] at e

/-- A single row is optimal on its image but moving it home has cost minus two. -/
theorem negative_arc :
    let M := fun _ : Fin 1 ↦ label 1
    let x := fun _ : Fin 1 ↦ leaf (0 : Fin 2)
    Injective M ∧ cost leaf x M = W leaf x (used M) ∧ delta leaf x M 0 0 = -2 := by
  refine ⟨injective_of_subsingleton _, ?_, ?_⟩
  · rw [show used (fun _ : Fin 1 ↦ label 1) = {label 1} by simp [used], singleton_work]
    simp [cost, label]
  norm_num [delta, src, label, apart (show (0 : Fin 2) ≠ 1 by decide)]

/-- Dropping optimality permits a strictly negative closed walk. -/
theorem reversed :
    let M := label
    let x := push (leaf (1 : Fin 2)) (fun _ : Fin 1 ↦ leaf 0)
    Injective M ∧ start M [1, 0] 0 = 0 ∧ walk leaf x M [1, 0] 0 < 0 ∧
      cost leaf x M ≠ W leaf x (used M) := by
  have hi : Injective label := fun _ _ h ↦ congrArg Sigma.fst h
  let x := push (leaf (1 : Fin 2)) (fun _ : Fin 1 ↦ leaf 0)
  have hn : walk leaf x label [1, 0] 0 < 0 := by
    norm_num [walk, delta, src, label, x, push, apart (show (0 : Fin 2) ≠ 1 by decide),
      apart (show (1 : Fin 2) ≠ 0 by decide)]
  exact ⟨hi, rfl, hn, fun ho ↦ hn.not_ge (no_negative_cycle hi ho _ _ rfl)⟩

/-- The false coefficient is defeated for every positive supply, even for one leaf. -/
theorem smaller {m : ℕ} [NeZero m] {c : Supply m} (p : Policy (StarPoint m) c) (hp : Legal p) :
    ∃ (n : ℕ) (x : Fin n → StarPoint m) (a : Fin n → Slot c), n ≤ c.total ∧
      Optimal leaf x a ∧ (2 * m - 2) * cost leaf x a < cost leaf x (run p x) :=
  defeats hp (by linarith)

/-- Equality of the coefficients at weight three for singleton support. -/
theorem singleton_tie : 1 + ((1 : ℕ) - 1 : ℝ) * (3 + 1) = 2 * (1 : ℕ) - 1 :=
  (coefficient 1 le_rfl (by norm_num : (1 : ℝ) ≤ 3)).mpr (Or.inl rfl)

end OnlineTransportation.WFA.Checks
