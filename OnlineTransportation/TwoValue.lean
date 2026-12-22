module

public import OnlineTransportation.RestrictedGame

/-!
# Exact value at one and two sites

The two-site expression uses all allowed requests. It is unchanged when
the arbitrary positive supplies change.
`one`, `two` and `two_free` give the exact rates.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.Game
open Function Finset

variable {D : Sites 2} {U : Set (Request D)} {p : Policy D} {R : ℝ}

/-- Fixed ties among nearest free sites. -/
def nearest {m : ℕ} (D : Sites m) : Rule D where
  pick F h x := leastBest F h x.x
  mem F h x := (leastBest_spec F h x.x).1

/-- Single-request obstruction followed by the occupied site. -/
def quotient (x : Request D) :=
  (min (x.x 0) (x.x 1) + D.d 0 1) / max (x.x 0) (x.x 1)

/-- Supply-independent two-site value. -/
def ratio (U : Set (Request D)) := sSup (quotient '' U)

/-- A single site is always exact, even if every permitted bill is zero. -/
theorem one (D : Sites 1) (c : Supply 1) (U : Set (Request D)) : Value c U 1 := by
  have h := singleton c _ ((nearest D).legal c)
  exact ⟨⟨le_rfl,_,fun xs _ hn ↦ ⟨h.1 xs hn,h.2 xs hn⟩⟩,fun _ h ↦ h.1⟩

private theorem denom (x : Request D) : 0 < max (x.x 0) (x.x 1) := by
  linarith [D.pos 0 1 (by decide),x.lower 0 1,le_max_left (x.x 0) (x.x 1),
    le_max_right (x.x 0) (x.x 1)]

theorem bounds (x : Request D) : 1 ≤ quotient x ∧ quotient x ≤ 3 := by
  rw [quotient,le_div_iff₀ (denom x),div_le_iff₀ (denom x)]
  rcases le_total (x.x 0) (x.x 1) with h|h
  · rw [min_eq_left h,max_eq_right h]
    constructor <;> linarith [x.lower 0 1,x.upper 1 0,D.symm 1 0]
  rw [min_eq_right h,max_eq_left h]
  constructor <;> linarith [x.lower 0 1,x.upper 0 1,D.symm 0 1]

theorem ratio_ge {x : Request D} (h : x ∈ U) : quotient x ≤ ratio U := by
  apply le_csSup _ (Set.mem_image_of_mem quotient h)
  refine ⟨3,?_⟩
  rintro _ ⟨y,_,rfl⟩
  exact (bounds y).2

private theorem one_le (hu : ∀ i, D.row i ∈ U) : 1 ≤ ratio U :=
  (bounds _).1.trans (ratio_ge (hu 0))

private theorem pair (i k : Fin 2) (ne : i ≠ k) :
    (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) := by
  fin_cases i <;> fin_cases k <;> simp_all

private theorem cover (hu : ∀ i, D.row i ∈ U) {x : Request D} (hx : x ∈ U)
    {k i : Fin 2} (g : x.x i ≤ x.x k) : Covers D (ratio U) k i x := by
  by_cases e : i = k
  · subst i; exact last_covers (one_le hu) _ _
  have h := (div_le_iff₀ (denom x)).mp (ratio_ge hx)
  intro j
  by_cases z : j = i
  · subst j
    linarith [mul_le_mul_of_nonneg_right (one_le hu) (x.nonneg i)]
  have f : j = k := by omega
  subst j
  rw [D.self,add_zero]
  rcases pair i k e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [D.symm 1 0]; rwa [min_eq_left g,max_eq_right g] at h
  rwa [min_eq_right g,max_eq_left g] at h

private theorem prior (c : Supply 2) (hu : ∀ i, D.row i ∈ U)
    (xs : List (Request D)) (hs : Allowed U xs) (k : Fin 2)
    (hk : k ∈ c.free (run ((nearest D).policy c) xs)) :
    Rows D (ratio U) k xs (run ((nearest D).policy c) xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx,h⟩ := allowed_cons.mp hs
    rw [run,Supply.mem_free,List.count_cons] at hk
    have h' : k ∈ c.free (run ((nearest D).policy c) xs) := Supply.mem_free.mpr (by omega)
    have g : (c.free (run ((nearest D).policy c) xs)).Nonempty := ⟨k,h'⟩
    rw [run,Rows]
    refine ⟨cover hu hx ?_,ih h h'⟩
    rw [Rule.policy,dite_eq_left g]
    exact (leastBest_spec _ g x.x).2 k h'

theorem two_upper (c : Supply 2) (hu : ∀ i, D.row i ∈ U) :
    Wins c U ((nearest D).policy c) (ratio U) := by
  apply of_full hu ((nearest D).legal c)
  intro xs hs hn b hl hb
  have h := (nearest D).legal c xs hn.le
  cases xs with
  | nil => simp [cost]
  | cons x xs =>
    let k := (nearest D).policy c xs (run ((nearest D).policy c) xs) x
    have hk := h k
    rw [run,List.count_cons_self] at hk
    have e := prior c hu xs (allowed_cons.mp hs).2 k (Supply.mem_free.mpr hk)
    apply cancel (k := k) _ h hb ((run_length _ _).trans hn) hl hn
    rw [run,Rows]
    exact ⟨last_covers (one_le hu) k _,e⟩

private theorem unit_lower (hu : ∀ i, D.row i ∈ U) (hp : Wins (units 2) U p R)
    (x : Request D) (hx : x ∈ U) : quotient x ≤ R := by
  let i := p [] [] x
  let k := p [x] [i] (D.row i)
  have g := hp [D.row i,x] (by simp [hu,hx]) (by simp)
  have hk : k ≠ i := by
    have h : [k,i].count i ≤ 1 := g.1 i
    intro e
    rw [e] at h
    simp at h
  have hb : (units 2).Fits [i,k] := by
    intro j
    simp [units,List.count_cons]
    split_ifs <;> omega
  have u : D.d i k + (x.x i + 0) ≤ R * (D.d i i + (x.x k + 0)) := g.2 _ rfl hb
  rw [D.self,zero_add,add_zero,add_zero] at u
  have hr : 0 ≤ R := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h.le (x.nonneg k),D.pos i k hk.symm,x.nonneg i]
  apply (div_le_iff₀ (denom x)).mpr
  rcases pair i k hk.symm with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] at u
  · linarith [min_le_left (x.x 0) (x.x 1),
      mul_le_mul_of_nonneg_left (le_max_right (x.x 0) (x.x 1)) hr]
  linarith [D.symm 0 1,min_le_right (x.x 0) (x.x 1),
    mul_le_mul_of_nonneg_left (le_max_left (x.x 0) (x.x 1)) hr]

theorem two_lower (c : Supply 2) (hu : ∀ i, D.row i ∈ U) (hp : Wins c U p R) :
    ratio U ≤ R := by
  let a := List.replicate (c.cap 0 - 1) (0 : Fin 2) ++ List.replicate (c.cap 1 - 1) 1
  have h : Removes c a (units 2) := by
    intro i
    have := c.pos 0
    have := c.pos 1
    fin_cases i <;> simp [a,units,List.count_replicate] <;>
      omega
  refine csSup_le ⟨_,Set.mem_image_of_mem quotient (hu 0)⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  exact unit_lower hu (pad hu hp h) x hx

/-- Whatever the allowed set containing the sites, the value is capacity invariant. -/
theorem two (D : Sites 2) (c : Supply 2) (U : Set (Request D))
    (hu : ∀ j, D.row j ∈ U) : Value c U (ratio U) := by
  refine ⟨⟨one_le hu,_,two_upper c hu⟩,?_⟩
  rintro _ ⟨_,p,h⟩
  exact two_lower c hu h

/-- The same value requires only the free set. -/
theorem two_free (D : Sites 2) (c : Supply 2) (U : Set (Request D))
    (hu : ∀ j, D.row j ∈ U) : FreeValue c U (ratio U) := by
  refine ⟨⟨one_le hu,_,rule_free _ _,two_upper c hu⟩,?_⟩
  rintro _ ⟨_,p,_,h⟩
  exact two_lower c hu h

end OnlineTransportation.Game
