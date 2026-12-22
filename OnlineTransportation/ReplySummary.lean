module

public import OnlineTransportation.ResidualChoice
public import OnlineTransportation.SupportMemory
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi

/-!
# Signed residual values suffice for one reply

`faithful` discards witness rows after forming the matrix. `encode` and `code_count`
bound the number of one-step summaries on a finite set of distance profiles.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Reply
open Function Finset

open Residual
variable {m n q : ℕ} {X : Type*} [PseudoMetricSpace X] {c : Supply m}
  {v : Fin m → X} {x z : Fin n → X} {M N : Fin n → Slot c} {γ : ℝ}

/-- The witnesses are discarded after recording their signed differences. -/
def values (v : Fin m → X) (x : Fin n → X) (M : Fin n → Slot c) :=
  fun u w ↦ ((matrix v x M).out w u).map (fun r ↦ delta v x M r w)

private theorem simulate (e : values v x M = values v z N) (r : Fin n) (w : Fin m) :
    ∃ s, src M s = src N r ∧ delta v x M s w ≤ delta v z N r w := by
  let u := src N r
  have d := congrFun (congrFun e u) w
  obtain ⟨t,ht,le⟩ : ∃ t, values v z N u w = some t ∧ t ≤ delta v z N r w := by
    have h := matrix_spec v z N u w
    unfold values
    cases a : (matrix v z N).out w u <;> rw [a] at h
    · exact (h r rfl).elim
    exact ⟨_,rfl,h.2 r rfl⟩
  rw [ht] at d
  have h := matrix_spec v x M u w
  unfold values at d
  cases a : (matrix v x M).out w u <;> rw [a] at h d
  · contradiction
  exact ⟨_,h.1,(Option.some.inj d).le.trans le⟩

private theorem dominant (hm : Injective M) (om : cost v x M = W v x (used M))
    (hn : Injective N) (on' : cost v z N = W v z (used N))
    (e : values v x M = values v z N) (y : X) (w : Fin m) :
    (bellman v x M y (m-1) w).val ≤ (bellman v z N y (m-1) w).val := by
  let f := fun j ↦ (bellman v x M y (m-1) j).val
  have a := prices hm om y
  have bound (L : List (Fin n)) (j : Fin m) : f j ≤ route v z N y L j := by
    induction L generalizing j with
    | nil => simpa [route,start,walk,f] using a.1 j
    | cons r L ih =>
      obtain ⟨s,hs,d⟩ := simulate e r j
      rw [route_cons,← hs]
      exact (a.2 s j).trans (add_le_add (ih _) d)
  rw [(shortest hn on' y w).2.1]
  exact bound _ _

variable [NeZero m]
open scoped Classical

/-- Use a single order of the labels, independent of the prefix. -/
def tie (c : Supply m) (P : Slot c → Prop) : Slot c :=
  if h : ∃ i, P i then
    (Set.exists_min_image {i | P i} (Fintype.equivFin (Slot c)) (Set.toFinite _) h).choose
  else ⟨0,0,c.pos 0⟩

/-- Resolve the best offer directly from a set of occupied columns. -/
def select (γ : ℝ) (v : Fin m → X) (x : Fin n → X) (A : Finset (Slot c)) (y : X) :=
  tie c (Best γ v x A y)

/-- Matching policy with fixed label ties. -/
def fixed (γ : ℝ) (v : Fin m → X) (c : Supply m) : Policy X c :=
  fun _ x a y ↦ select γ v x (used a) y

theorem minimizes (γ : ℝ) (v : Fin m → X) (c : Supply m) :
    Minimizes γ v (fixed γ v c) := by
  intro n x hn y
  have h := exists_best γ v x (run (fixed γ v c) x) y hn
  let P := Best γ v x (used (run (fixed γ v c) x)) y
  change P (tie c P)
  unfold tie P
  rw [dite_eq_left h]
  exact (Set.exists_min_image {i | P i} (Fintype.equivFin (Slot c))
    (Set.toFinite _) h).choose_spec.1

/-- Choose an optimal auxiliary matching on the actual occupied columns. -/
def auxiliary (γ : ℝ) (v : Fin m → X) (c : Supply m) (x : Fin n → X) :=
  if h : n ≤ c.total then (attain_W v x (Minimizes.legal (minimizes γ v c) x h)).choose
  else run (fixed γ v c) x

private theorem aux (γ : ℝ) (v : Fin m → X) (c : Supply m) (x : Fin n → X)
    (h : n ≤ c.total) :
    let M := auxiliary γ v c x
    Injective M ∧ used M = used (run (fixed γ v c) x) ∧ cost v x M = W v x (used M) := by
  obtain ⟨a,b,d⟩ := (attain_W v x (Minimizes.legal (minimizes γ v c) x h)).choose_spec
  simp only [auxiliary,dite_eq_left h]
  exact ⟨a,b,d.trans (congrArg (W v x) b.symm)⟩

/-- One optional real per ordered pair. -/
def summary (γ : ℝ) (v : Fin m → X) (c : Supply m) :
    Memory.State X (Fin m → Fin m → Option ℝ) :=
  fun _ x ↦ values v x (auxiliary γ v c x)

/-- For one reply, equality of values suffices even if the minimizing rows differ. -/
theorem faithful (γ : ℝ) (v : Fin m → X) (c : Supply m) :
    Memory.Faithful (fixed γ v c) (summary γ v c) := by
  intro n x z hn he e y
  obtain ⟨hm,em,om⟩ := aux γ v c x hn.le
  obtain ⟨hz,ez,oz⟩ := aux γ v c z hn.le
  let M := auxiliary γ v c x
  let N := auxiliary γ v c z
  have eq : used M = used N := em.trans (he.trans ez.symm)
  have ef : key γ v y (bellman v x M y (m-1)) = key γ v y (bellman v z N y (m-1)) := by
    funext w
    have u := le_antisymm (dominant hm om hz oz e y w) (dominant hz oz hm om e.symm y w)
    unfold key
    rw [u]
  apply congrArg (tie c)
  rw [← em,← ez]
  funext i
  apply propext
  by_cases hi : i ∈ used M
  · have h : i ∈ used N := eq ▸ hi
    exact iff_of_false (fun g ↦ g.1 hi) (fun g ↦ g.1 h)
  have hj : i ∉ used N := eq ▸ hi
  refine (best_iff hm om γ y i hi).trans (Iff.trans ?_ (best_iff hz oz γ y i hj).symm)
  rw [eq,ef]

/-- A separate absent symbol and one profile index for each possible present value. -/
abbrev Code (m q : ℕ) := Fin m → Fin m → Option (Fin q)

omit [NeZero m] in
theorem code_count (m q : ℕ) : Fintype.card (Code m q) = (q+1)^(m^2) := by
  simp [Code,pow_two,pow_mul]

/-- At most q profiles are permitted. Only their distances have to agree. -/
def Allowed (v : Fin m → X) (T : Fin q → Fin m → ℝ) (x : Fin n → X) :=
  ∀ r, ∃ j, ∀ w, dist (x r) (v w) = T j w

/-- A common decoder for every allowed prefix. The encoded values determine
the next reply by faithfulness, given the current occupancy. -/
theorem encode (γ : ℝ) (v : Fin m → X) (c : Supply m) (T : Fin q → Fin m → ℝ)
    (hx : Allowed v T x) :
    ∃ b : Code m q, summary γ v c n x =
      fun u w ↦ (b u w).map (fun j ↦ T j w - T j u) := by
  choose f hf using hx
  let M := auxiliary γ v c x
  refine ⟨fun u w ↦ ((matrix v x M).out w u).map f,?_⟩
  funext u w
  have h := matrix_spec v x M u w
  change values v x M u w = _
  unfold values
  dsimp only
  cases e : (matrix v x M).out w u <;> rw [e] at h
  · rfl
  simp only [Option.map_some,delta,h.1,hf]

end OnlineTransportation.WFA.Reply
