module

public import OnlineTransportation.FreeCycles
public import Mathlib.Data.List.Basic

/-!
# Prices indexed by the order of exhaustion

We use reverse times, so the last site to fill has the smallest time.
A site assigned before its last slot disappears also wins against all
sites that outlast it. It suffices to price these comparisons.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation
open Finset

variable {m : ℕ} {D : Sites m}

def bill (p : Fin m → ℝ) (a : List (Fin m)) := ∑ i, (a.count i : ℝ) * p i

namespace Exhaustion

abbrev Rank (m : ℕ) := Fin m → Fin m → ℕ

/-- If i wins a request originating at v, i wins on this suffix too. -/
def Wins (s : Finset (Fin m)) (r : Rank m) (t : Fin m → ℕ) (v i : Fin m) : Prop :=
  ∀ j ∈ s, t j ≤ t i → r v i ≤ r v j

/-- A single ranking for each request, independent of the available set. -/
def MPFS (R : Rule D) : Prop :=
  ∃ f : Request D → Fin m → ℕ, ∀ x, Function.Injective (f x) ∧
    ∀ F h, ∀ j ∈ F, f x (R.pick F h x) ≤ f x j

structure Scheme (D : Sites m) where
  ρ : ℝ
  z : Fin m → ℝ
  rank : Rank m
  inj : ∀ v, Function.Injective (rank v)

namespace Scheme
variable (A : Scheme D)

def origin [NeZero m] (x : Request D) : Fin m :=
  leastBest univ univ_nonempty (fun i ↦ (1 + A.ρ) * x.x i + A.z i)

def rule [NeZero m] : Rule D where
  pick F h x := leastBest F h (fun i ↦ A.rank (A.origin x) i)
  mem F h _ := (leastBest_spec F h _).1

theorem mpfs [NeZero m] : MPFS A.rule := by
  refine ⟨fun x ↦ A.rank (A.origin x), fun x ↦ ⟨A.inj _, ?_⟩⟩
  intro F h j hj
  exact_mod_cast (leastBest_spec F h (fun i ↦ (A.rank (A.origin x) i : ℝ))).2 j hj

/-- Moving from the origin can cost more than a direct assignment.
The price drop must pay at least that direct distance. -/
def Sound : Prop :=
  0 ≤ A.ρ ∧ ∀ t : Fin m → ℕ, Function.Injective t →
    ∃ p : Fin m → ℝ,
      (∀ v i, Wins univ A.rank t v i → D.d v i ≤ p v - p i) ∧
      (∀ v j, p v - p j ≤ A.ρ * D.d v j + A.z v - A.z j)

end Scheme

theorem bill_cons (p : Fin m → ℝ) (i : Fin m) (a : List (Fin m)) :
    bill p (i :: a) = p i + bill p a := by
  simp only [bill, List.count_cons, beq_iff_eq, Nat.cast_add, add_mul, sum_add_distrib]
  simp [ite_mul, add_comm]

variable [NeZero m]

/-- Generic price cancellation for an order chosen after the run. -/
theorem priced {R : ℝ} (c : Supply m) (r : Rule D)
    (pay : ∀ t : Fin m → ℕ, Function.Injective t → ∃ p : Fin m → ℝ,
      ∀ F h x, (∀ j, t j ≤ t (r.pick F h x) → j ∈ F) → ∀ j,
        x.x (r.pick F h x) + p (r.pick F h x) ≤ R * x.x j + p j) :
    Competitive c (r.policy c) R := by
  refine competitive_of_full c _ (r.legal c) fun xs hn a hl ha ↦ ?_
  let b := run (r.policy c) xs
  have hb : c.Fits b := r.legal c xs hn.le
  have full := hb.full ((run_length _ _).trans hn)
  let t := fun i ↦ b.idxOf i
  have mem (i) : i ∈ b := List.count_pos_iff.mp (by rw [full]; exact c.pos i)
  have inj : Function.Injective t := by
    intro i j e
    have h : ∀ i, b[t i]? = some i := fun i ↦ by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (mem i)), List.getElem_idxOf]
    exact Option.some.inj ((h i).symm.trans ((congrArg (b[·]?) e).trans (h j)))
  obtain ⟨p, hp⟩ := pay t inj
  have bound (ys : List (Request D)) (z : List (Fin m)) (hz : z.length = ys.length)
      (l : List (Fin m)) (e : b = l ++ run (r.policy c) ys) :
      cost ys (run (r.policy c) ys) + bill p (run (r.policy c) ys) ≤
        R * cost ys z + bill p z := by
    induction ys generalizing z l with
    | nil => simp [List.length_eq_zero_iff.mp hz, cost, run]
    | cons x ys ih =>
      cases z with
      | nil => simp at hz
      | cons j z =>
        simp only [List.length_cons, Nat.succ.injEq] at hz
        let u := run (r.policy c) ys
        let i := r.policy c ys u x
        change b = l ++ i :: u at e
        rw [List.append_cons] at e
        have h1 := ih z hz (l ++ [i]) e
        have free (k) (hk : t k ≤ t i) : k ∈ c.free u := by
          have pref : l ++ [i] <+: b := ⟨u, e.symm⟩
          have hi : i ∈ l ++ [i] := by simp
          have hk' := (pref.mem_iff_idxOf_lt_length k).mpr
            (hk.trans_lt ((pref.mem_iff_idxOf_lt_length i).mp hi))
          have q := List.count_pos_iff.mpr hk'
          have y := full k
          rw [e, List.count_append] at y
          exact Supply.mem_free.mpr (by omega)
        have he : i = r.pick _ ⟨i, free i le_rfl⟩ x := dite_eq_left _
        have h2 := hp _ ⟨i, free i le_rfl⟩ x (by rw [← he]; exact free) j
        rw [← he] at h2
        rw [run, cost, cost, bill_cons, bill_cons]
        dsimp [i, u] at h2
        linarith only [h1, h2]
  have eq : bill p b = bill p a := sum_congr rfl fun i _ ↦ by rw [full, ha.full (hl.trans hn)]
  exact le_of_add_le_add_right ((bound xs a hl [] rfl).trans_eq
    (congrArg (_ + ·) eq.symm))

theorem Scheme.competitive {A : Scheme D} (h : A.Sound) (c : Supply m) :
    Competitive c (A.rule.policy c) (1 + 2 * A.ρ) := by
  apply priced
  intro t ht
  obtain ⟨p, hp, hb⟩ := h.2 t ht
  refine ⟨p, fun F hf x hw j ↦ ?_⟩
  let v := A.origin x
  let i := A.rule.pick F hf x
  have win : Wins univ A.rank t v i :=
    fun k _ hk ↦ by
      exact_mod_cast (leastBest_spec F hf (fun u ↦ (A.rank v u : ℝ))).2 k (hw k hk)
  have e : (1 + A.ρ) * x.x v + A.z v ≤ (1 + A.ρ) * x.x j + A.z j :=
    (leastBest_spec univ univ_nonempty (fun u ↦ (1 + A.ρ) * x.x u + A.z u)).2 j (mem_univ j)
  change x.x i + p i ≤ _
  linarith only [hp v i win, hb v j, e, x.upper i v, mul_le_mul_of_nonneg_left (x.lower v j) h.1]

end Exhaustion
end OnlineTransportation
