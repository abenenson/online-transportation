module

public import OnlineTransportation.MatchingBound

/-!
# Priced matching on a four-entry cost matrix

The score uses exact-image work. Eligibility is evaluated on the new prefix.
The direct and shifted costs used in the analysis are derived from the matrix.
`ordinary` supplies a legal policy and `shifts` proves the required inequalities.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Priced
open Function Finset

variable {m n : ℕ} {c : Supply m} {X : Type*} {x : Fin n → X}
  {a : Fin n → Slot c} {p : Policy X c}

/-- Known marginal charges, in nondecreasing order within each site. -/
structure Charges (c : Supply m) where
  w : Slot c → ℝ
  nonneg : ∀ i, 0 ≤ w i
  mono : ∀ j, Monotone fun l ↦ w ⟨j,l⟩

/-- The four-entry condition on a nonnegative transportation matrix. -/
structure Tariff (X : Type*) (c : Supply m) extends Charges c where
  α : ℝ
  one : 1 ≤ α
  h : X → Fin m → ℝ
  pos : ∀ x j, 0 ≤ h x j
  quad : ∀ x y j k, h x k ≤ h x j + α * h y j + h y k

variable (T : Tariff X c)

/-- Marginal cost on a labelled column. -/
def edge (y : X) (i : Slot c) := T.h y i.1 + T.w i

/-- Actual cost with labels. -/
def base (x : Fin n → X) (a : Fin n → Slot c) := ∑ r, edge T (x r) (a r)

/-- Work with precisely the given labels. -/
def work (x : Fin n → X) (A : Finset (Slot c)) :=
  sInf (base T x '' {a | Injective a ∧ used a = A})

/-- Site eligibility depending only on the prefix. -/
abbrev Menu (X : Type*) (m : ℕ) := ∀ {n : ℕ}, (Fin n → X) → Finset (Fin m)

/-- All sites are eligible. -/
def all : Menu X m := fun _ ↦ univ

/-- Scaled score including marginal charges. -/
def bid (x : Fin n → X) (A : Finset (Slot c)) (y : X) (i : Slot c) :=
  edge T y i + T.α * work T (push y x) (insert i A)

/-- Every minimizing decision at a reachable prefix is allowed. -/
def Rule (E : Menu X m) (p : Policy X c) : Prop :=
  ∀ {n} (x : Fin n → X), n < c.total → ∀ y,
    let A := used (run p x)
    let i := p n x (run p x) y
    i ∉ A ∧ i.1 ∈ E (push y x) ∧
      ∀ k ∉ A, k.1 ∈ E (push y x) → bid T x A y i ≤ bid T x A y k

/-- The largest observed increase from column j to column k. -/
def gap (j k : Fin m) := sSup (Set.range fun y ↦ T.h y k - T.h y j)

/-- A row shift using the same anchor j. -/
def shift (j : Fin m) (y : X) :=
  sSup (Set.range fun k ↦ gap T j k - T.h y k)

theorem alpha_pos : 0 ≤ T.α := zero_le_one.trans T.one

theorem edge_pos (y : X) (i : Slot c) : 0 ≤ edge T y i :=
  add_nonneg (T.pos _ _) (T.nonneg _)

theorem base_push (y : X) (i : Slot c) :
    base T (push y x) (push i a) = edge T y i + base T x a := by
  simp [base, Fin.sum_univ_succ, push]

theorem base_pos : 0 ≤ base T x a := sum_nonneg fun _ _ ↦ edge_pos _ _ _

theorem attain_work (x : Fin n → X) (ha : Injective a) :
    ∃ M : Fin n → Slot c, Injective M ∧ used M = used a ∧
      base T x M = work T x (used a) := by
  obtain ⟨M, ⟨hi,hu⟩, e, _⟩ := attain (base T x)
    (s := {b | Injective b ∧ used b = used a}) ⟨a,ha,rfl⟩
  exact ⟨M,hi,hu,e⟩

theorem work_le (ha : Injective a) : work T x (used a) ≤ base T x a := by
  obtain ⟨M, _, e, h⟩ := attain (base T x)
    (s := {b | Injective b ∧ used b = used a}) ⟨a,ha,rfl⟩
  exact e.ge.trans (h a ⟨ha,rfl⟩)

variable {T} {E : Menu X m}

/-- Minimizing rules never reuse a label. -/
theorem Rule.legal (hp : Rule T E p) : Legal p := by
  intro n x
  induction x using Fin.consInduction with
  | elim0 => exact fun _ ↦ injective_of_subsingleton _
  | cons y x ih =>
    intro hn
    rw [run_push, inj_push]
    exact ⟨(hp x hn y).1, ih (Nat.le_of_succ_le hn)⟩

variable (T)

/-- Eligibility may depend on the new request. -/
theorem policy [NeZero m] (E : Menu X m)
    (cap : ∀ {n} (x : Fin n → X), n ≤ c.total →
      ∃ a : Fin n → Slot c, Injective a ∧ ∀ r, (a r).1 ∈ E x) :
    ∃ p : Policy X c, Legal p ∧ Rule T E p := by
  classical
  let S := fun {n} (x : Fin n → X) (A : Finset (Slot c)) (y : X) ↦
    {k : Slot c | k ∉ A ∧ k.1 ∈ E (push y x)}
  let p : Policy X c := fun _ x a y ↦
    if h : (S x (used a) y).Nonempty then
      (Set.exists_min_image _ (bid T x (used a) y) (Set.toFinite _) h).choose
    else ⟨0,0,c.pos 0⟩
  have hr : Rule T E p := by
    intro n x hn y
    obtain ⟨a,ha,h⟩ := cap (push y x) hn
    have small : (used (run p x)).card < (used a).card := by
      rw [used_card ha]
      exact Nat.lt_succ_of_le (card_image_le.trans (card_fin _).le)
    obtain ⟨i,hi,hu⟩ := exists_mem_notMem_of_card_lt_card small
    obtain ⟨r,rfl⟩ := mem_used.mp hi
    have hs : (S x (used (run p x)) y).Nonempty := ⟨a r,hu,h r⟩
    have hh := (Set.exists_min_image _ (bid T x (used (run p x)) y) (Set.toFinite _) hs).choose_spec
    dsimp only
    let A := run p x
    have eq : p n x A y =
        (Set.exists_min_image _ (bid T x (used A) y) (Set.toFinite _) hs).choose :=
      dite_eq_left hs
    rw [show p n x (run p x) y = _ from eq]
    exact ⟨hh.1.1,hh.1.2,fun k hk he ↦ hh.2 k ⟨hk,he⟩⟩
  exact ⟨p,hr.legal,hr⟩

/-- Existence for every supply on a nonempty set of sites. -/
theorem ordinary [NeZero m] : ∃ p : Policy X c, Legal p ∧ Rule T all p := by
  apply policy T all
  intro n x hn
  obtain ⟨a,ha⟩ := feasible hn
  exact ⟨a,ha,fun _ ↦ mem_univ _⟩

theorem gap_ge (y : X) (j k : Fin m) : T.h y k - T.h y j ≤ gap T j k := by
  apply le_csSup _ (Set.mem_range_self y)
  refine ⟨T.α * T.h y j + T.h y k, ?_⟩
  rintro _ ⟨x,rfl⟩
  linarith only [T.quad x y j k]

theorem diagonal (y : X) (j : Fin m) : gap T j j = 0 := by
  apply le_antisymm
  · refine csSup_le ⟨_, Set.mem_range_self y⟩ ?_
    rintro _ ⟨x,rfl⟩
    exact sub_nonpos.mpr le_rfl
  simpa using gap_ge T y j j

/-- The simultaneous upper and lower shifts are consequences of the four-entry bound. -/
theorem shifts (y : X) (j k : Fin m) :
    -(T.α * T.h y k) ≤ gap T j k - shift T j y ∧
      gap T j k - shift T j y ≤ T.h y k := by
  have low : gap T j k - T.h y k ≤ shift T j y :=
    le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self k)
  refine ⟨?_, by linarith⟩
  suffices shift T j y ≤ gap T j k + T.α * T.h y k by linarith
  apply csSup_le ⟨_, Set.mem_range_self k⟩
  rintro _ ⟨l,rfl⟩
  apply sub_le_iff_le_add.mpr
  apply csSup_le ⟨_, Set.mem_range_self y⟩
  rintro _ ⟨z,rfl⟩
  linarith only [gap_ge T z j k, T.quad z y k l]

end OnlineTransportation.WFA.Priced
