module

public import OnlineTransportation.ResidualIdentity

/-!
# Selecting a minimizing free label without scanning capacity

Keep the occupied copies at each site numbered consecutively from zero. `choose_spec`
certifies an indexed scan of the sites. `best_iff` works even for a noncanonical image.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Residual
open Function Finset

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] {c : Supply m}
  {v : Fin m → X} {x : Fin n → X} {M : Fin n → Slot c} {γ : ℝ} {y : X}

/-- Only this site score is needed online. -/
def key (γ : ℝ) (v : Fin m → X) (y : X) (d : Fin m → Label n) (u : Fin m) :=
  dist y (v u) + γ * (d u).val

/-- The residual score differs from the matching score by a common offset. -/
theorem best_iff (hM : Injective M) (ho : cost v x M = W v x (used M))
    (γ : ℝ) (y : X) (i : Slot c) (hi : i ∉ used M) :
    let f := key γ v y (bellman v x M y (m - 1))
    Best γ v x (used M) y i ↔ ∀ j ∉ used M, f i.1 ≤ f j.1 := by
  have h (j : Slot c) (hj : j ∉ used M) :
      key γ v y (bellman v x M y (m - 1)) j.1 =
        score γ v x (used M) y j - γ * W v x (used M) := by
    rw [key, (residual hM ho y j hj).1, score]
    ring
  simp only [Best, hi, not_false_eq_true, true_and]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [h i hi, h j hj, sub_le_sub_iff_right]

/-- The count at each site is the index of the next unused copy. -/
def Packed (A : Finset (Slot c)) (l : Fin m → ℕ) : Prop :=
  ∀ i : Slot c, i ∈ A ↔ i.2.val < l i.1

/-- Inspect only the next unused index. -/
def candidate (c : Supply m) (l : Fin m → ℕ) (u : Fin m) : Option (Slot c) :=
  if h : l u < c.cap u then some ⟨u, l u, h⟩ else none

/-- Compare an available site to the current winner. -/
def compareAt (c : Supply m) (l : Fin m → ℕ) (f : Fin m → ℝ) (u : Fin m)
    (z : Option (Slot c)) :=
  match candidate c l u, z with
  | none, _ => z
  | some i, none => some i
  | some i, some j => if f i.1 < f j.1 then some i else some j

/-- The budget covers the counter and capacity reads, comparison, label construction,
at most two key evaluations, comparison, retention and control. -/
def choose (c : Supply m) (l : Fin m → ℕ) (f : Fin m → ℝ) :=
  sweep 32 (compareAt c l f) ⟨none, 1⟩ (List.finRange m)

private def Winner (c : Supply m) (l : Fin m → ℕ) (f : Fin m → ℝ) (U : List (Fin m)) :
    Option (Slot c) → Prop
  | none => ∀ u ∈ U, candidate c l u = none
  | some i => candidate c l i.1 = some i ∧
      ∀ u ∈ U, ∀ j, candidate c l u = some j → f i.1 ≤ f j.1

private theorem winner (c : Supply m) (l : Fin m → ℕ) (f : Fin m → ℝ) (U : List (Fin m)) :
    Winner c l f U (U.foldr (compareAt c l f) none) := by
  induction U with
  | nil => exact fun _ h ↦ (List.not_mem_nil h).elim
  | cons u U ih =>
    rw [List.foldr_cons]
    generalize U.foldr (compareAt c l f) none = z at ih ⊢
    unfold compareAt
    cases e : candidate c l u with
    | none =>
      cases g : z <;> rw [g] at ih <;> simp_all [Winner]
      exact ih.2
    | some i =>
      have hi : i.1 = u := by
        unfold candidate at e
        split at e
        · cases e
          rfl
        contradiction
      cases g : z with
      | none =>
        rw [g] at ih
        refine ⟨by rw [hi, e], ?_⟩
        intro t ht j hj
        rcases List.mem_cons.mp ht with rfl | ht
        · rw [e] at hj
          cases hj
          exact le_rfl
        rw [ih t ht] at hj
        contradiction
      | some k =>
        rw [g] at ih
        obtain ⟨hk, hl⟩ := ih
        simp only
        split
        · rename_i hlt
          refine ⟨by rw [hi, e], ?_⟩
          intro t ht j hj
          rcases List.mem_cons.mp ht with rfl | ht
          · rw [e] at hj
            cases hj
            exact le_rfl
          exact hlt.le.trans (hl t ht j hj)
        · rename_i hn
          refine ⟨hk, ?_⟩
          intro t ht j hj
          rcases List.mem_cons.mp ht with rfl | ht
          · rw [e] at hj
            cases hj
            exact le_of_not_gt hn
          exact hl t ht j hj

variable {A : Finset (Slot c)} {l : Fin m → ℕ}

private theorem available (ha : Packed A l) (i : Slot c) (hi : i ∉ A) :
    ∃ j, candidate c l i.1 = some j ∧ j.1 = i.1 := by
  have h := Nat.le_of_not_lt (mt (ha i).mpr hi)
  rw [candidate, dite_eq_left (h.trans_lt i.2.isLt)]
  exact ⟨_, rfl, rfl⟩

/-- A scan of m sites suffices for minimization over all free labels. -/
theorem choose_spec (ha : Packed A l) (f : Fin m → ℝ) (hn : A.card < c.total) :
    ∃ i, (choose c l f).out = some i ∧ i ∉ A ∧ i.2.val = l i.1 ∧
      ∀ j ∉ A, f i.1 ≤ f j.1 := by
  have hs : Winner c l f (List.finRange m) (choose c l f).out := winner _ _ _ _
  cases e : (choose c l f).out with
  | none =>
    rw [e] at hs
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (univ : Finset (Slot c)).card by rwa [card_univ, card_slot])
    obtain ⟨j, h, _⟩ := available ha i hi
    rw [hs _ (List.mem_finRange _)] at h
    contradiction
  | some i =>
    rw [e] at hs
    obtain ⟨h, hl⟩ := hs
    have hi : i.2.val = l i.1 := by
      unfold candidate at h
      split at h
      · have he := Option.some.inj h
        exact congrArg (fun j : Slot c ↦ j.2.val) he.symm
      contradiction
    refine ⟨i, rfl, by rw [ha, hi]; exact lt_irrefl _, hi, ?_⟩
    intro j hj
    obtain ⟨k, hk, he⟩ := available ha j hj
    exact (hl _ (List.mem_finRange _) k hk).trans_eq (congrArg f he)

/-- Increment the selected counter. -/
def bump (l : Fin m → ℕ) (u : Fin m) := update l u (l u + 1)

theorem Packed.step (ha : Packed A l) (i : Slot c) (hi : i.2.val = l i.1) :
    Packed (insert i A) (bump l i.1) := by
  rintro ⟨j, a⟩
  rcases i with ⟨u, b⟩
  change b.val = l u at hi
  rw [mem_insert, ha, bump]
  by_cases h : j = u
  · subst j
    simp only [update_self, Sigma.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff]
    omega
  simp [h]

end OnlineTransportation.WFA.Residual
