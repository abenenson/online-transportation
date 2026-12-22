module

public import OnlineTransportation.Opening

/-!
# Directed and symmetric metric specializations

Apply the same rules to request-to-site arcs. At zero marginal prices and
unit coefficient in a metric the rule is the original matching algorithm.
`directed` gives the support bound. `metric_bill` and `symmetric` recover metric matching.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Priced
open Function Finset

variable {m n : ℕ} {c : Supply m} {X : Type*} {x : Fin n → X}
  {a : Fin n → Slot c} {p : Policy X c}
  {α : ℝ}

/-- Directed distances with bounded reversal. -/
structure Directed (X : Type*) (α : ℝ) where
  cost : X → X → ℝ
  one : 1 ≤ α
  pos : ∀ x y, 0 ≤ cost x y
  self : ∀ x, cost x x = 0
  sep : ∀ x y, x ≠ y → 0 < cost x y
  tri : ∀ x y z, cost x z ≤ cost x y + cost y z
  rev : ∀ x y, cost x y ≤ α * cost y x

/-- The four-entry bound follows by going through a site and a second request. -/
def arcs (d : Directed X α) (v : Fin m → X) (w : Charges c) : Tariff X c where
  toCharges := w
  α := α
  one := d.one
  h y i := d.cost y (v i)
  pos _ _ := d.pos _ _
  quad x y j k := by
    linarith only [d.tri x (v j) (v k),d.tri (v j) y (v k),d.rev (v j) y]

/-- Every bounded-asymmetry instance has the scaled policy and support bound. -/
theorem directed [NeZero m] (d : Directed X α) (v : Fin m → X) (w : Charges c) :
    ∃ p : Policy X c, Legal p ∧ Rule (arcs d v w) all p ∧
      ∀ {n} (x : Fin n → X), n ≤ c.total → ∀ a, BilledOptimal (arcs d v w) x a →
        bill (arcs d v w) x (run p x) ≤
          (1 + ((support a).card - 1 : ℝ)*(α+1)) * bill (arcs d v w) x a := by
  obtain ⟨p,h,hp⟩ := ordinary (arcs d v w)
  exact ⟨p,h,hp,fun _ hn _ ha ↦ convex _ hp hn ha⟩

/-- Unpriced capacity. -/
def freeCopies (c : Supply m) : Charges c where
  w _ := 0
  nonneg _ := le_rfl
  mono _ _ _ _ := le_rfl

/-- No charge on opening. -/
def freeSites (m : ℕ) : Fees m := ⟨fun _ ↦ 0,fun _ ↦ le_rfl⟩

theorem free_bill (T : Tariff X c) (hz : ∀ i, T.w i = 0) :
    bill T x a = ∑ r, T.h (x r) (a r).1 := by simp [bill,hz]

theorem free_total (T : Tariff X c) :
    totalBill T (freeSites m) x a = bill T x a := by simp [totalBill, paid, freeSites]

variable [PseudoMetricSpace X] (v : Fin m → X)

/-- Ordinary metric assignment as an instance of the four-entry rule. -/
def metric (v : Fin m → X) (c : Supply m) : Tariff X c where
  toCharges := freeCopies c
  α := 1
  one := le_rfl
  h y i := dist y (v i)
  pos _ _ := dist_nonneg
  quad x y j k := by
    linarith only [dist_triangle x (v j) (v k),dist_triangle_left (v j) (v k) y]

/-- Zero marginal charges give the same costs, exactly the same optimal
assignments and a common minimizer at each permissible stopping time. -/
theorem metric_bill (c : Supply m) (x : Fin n → X) :
    (∀ a, bill (metric v c) x a = cost v x a) ∧
    (∀ a, BilledOptimal (metric v c) x a ↔ Optimal v x a) ∧
    (n ≤ c.total → ∃ a, BilledOptimal (metric v c) x a ∧ Optimal v x a) := by
  have e (a) : bill (metric v c) x a = cost v x a := free_bill _ (fun _ ↦ rfl)
  have u (a) : BilledOptimal (metric v c) x a ↔ Optimal v x a := by
    simp only [BilledOptimal,Optimal,e]
  refine ⟨e,u,fun hn ↦ ?_⟩
  obtain ⟨a,h⟩ := exists_optimal v c x hn
  exact ⟨a,(u a).mpr h,h⟩

theorem metric_base : base (metric v c) x a = cost v x a := by
  simp [base,edge,metric,freeCopies,cost]

theorem metric_work (x : Fin n → X) (A : Finset (Slot c)) :
    work (metric v c) x A = W v x A := by
  have e : base (metric v c) x = cost (c := c) v x := funext fun _ ↦ metric_base _
  rw [work,e,W]

/-- The two formulations have exactly the same minimizing ties. -/
theorem symmetric (p : Policy X c) : Rule (metric v c) all p ↔ Minimizes 1 v p := by
  have h (y : X) (i : Slot c) : edge (metric v c) y i = dist y (v i.1) := by
    simp [edge,metric,freeCopies]
  have g : (metric v c).α = 1 := rfl
  simp only [Rule,all,mem_univ,true_and,forall_const,bid,metric_work,h,g,
    Minimizes,Best,score]

end OnlineTransportation.WFA.Priced
