module

public import OnlineTransportation.FiveInterior

/-!
# Legal policies and prices before center exhaustion

The only possible departure from nearest service is an interior request at
the instant when exactly the two endpoints remain.
`upper` covers all allowed prefixes, including those ending before exhaustion.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.Game.Five
open Function Finset

variable {k : ℕ} {x y : Request D} {xs : List (Request D)}
  {i j l : Fin 3} {a : List (Fin 3)} {R : ℝ} {p : Policy D}
  {history : Bool}

open scoped Classical

/-- Both rules use the same ordinary transitions. -/
def defend (history : Bool) (k : ℕ) : Policy D := fun xs a x ↦
  if (supply k).free a = {1,2} ∧ Interior x then choose history xs x
  else (nearest D).policy (supply k) xs a x

/-- Both defenses obey the hard capacities on every prefix. -/
theorem legal (history : Bool) (k : ℕ) : Legal (supply k) (defend history k) := by
  intro xs hn
  induction xs with
  | nil => simp [run,Supply.Fits]
  | cons x xs ih =>
    have g := (supply k).available (a := run (defend history k) xs) (by simpa using hn)
    rw [run]
    apply (ih (by simp at hn; omega)).cons
    rw [defend]
    split
    next h =>
      rw [h.1,mem_insert,mem_singleton]
      exact endpoints (chosen _ _ _)
    rw [Rule.policy,dite_eq_left g]
    exact Rule.mem _ _ _ _

/-- The version using only the last vote depends just on vacancies and the new request. -/
theorem vacancy (k : ℕ) : Free (supply k) (defend false k) := by
  intro xs ys _ _ h x
  simp only [defend,h,choose,Bool.false_eq_true,ite_false,Rule.policy]

theorem usual {b : Bool} (h : ¬ ((supply k).free a = {1,2} ∧ Interior x))
    (hj : j ∈ (supply k).free a) :
    x.x (defend b k xs a x) ≤ x.x j := by
  have g : ((supply k).free a).Nonempty := ⟨j,hj⟩
  rw [defend,ite_eq_right h,Rule.policy,dite_eq_left g]
  exact (leastBest_spec _ g x.x).2 _ hj

theorem standard {b : Bool} (h : 0 ∈ (supply k).free a)
    (hj : j ∈ (supply k).free a) : x.x (defend b k xs a x) ≤ x.x j := by
  apply usual _ hj
  intro g
  rw [g.1] at h
  simp at h

theorem earlier (h : l ∈ (supply k).free (i::a)) : l ∈ (supply k).free a := by
  rw [Supply.mem_free,List.count_cons] at h
  rw [Supply.mem_free]
  omega

theorem available (hk : 0 < k) (hn : a.length < k) : 0 ∈ (supply k).free a := by
  rw [Supply.mem_free,cap hk,ite_eq_left rfl]
  exact List.count_le_length.trans_lt hn

theorem after (hk : 0 < k) (h : 0 ∉ (supply k).free a) (hn : a.length ≤ k) :
    a.count 0 = a.length ∧ (supply k).free a = {1,2} := by
  rw [Supply.mem_free,cap hk,ite_eq_left rfl] at h
  have g := counts3 a
  refine ⟨by omega,?_⟩
  ext j
  rw [Supply.mem_free,cap hk,mem_insert,mem_singleton]
  fin_cases j <;> simp <;> omega

private theorem local_cover (hi : x.x i = 0) (hr : 1 ≤ R) (l) :
    Covers D R l i x := by
  intro j
  have g := x.lower j i
  linarith [D.tri l j i,mul_le_mul_of_nonneg_right hr (x.nonneg j)]

private theorem center_cover (h : x.x 0 ≤ x.x l) (hr : 3 ≤ R) : Covers D R l 0 x := by
  by_cases hl : l = 0
  · subst l; exact last_covers (by linarith) _ _
  intro j
  have g := mul_le_mul_of_nonneg_right hr (x.nonneg j)
  rw [D.symm l 0,center hl]
  by_cases hj : j = 0
  · subst j
    rw [D.symm,center hl]
    linarith [x.nonneg 0]
  by_cases ne : l = j
  · subst j
    rw [D.self]
    linarith [center hl,x.lower 0 l]
  rw [apart hl hj ne]
  linarith [x.upper 0 j,D.symm j 0,center hj,x.nonneg j]

theorem normal (hx : x ∈ fivePoints) (hc : 0 ∈ (supply k).free a)
    (hl : l ∈ (supply k).free a) :
    Covers D (rate history k) l (defend history k xs a x) x := by
  let i := defend history k xs a x
  have h : x.x i ≤ x.x 0 := standard hc hc
  have hr := rate_ge history k
  by_cases g : i = 0
  · have u : x.x i ≤ x.x l := standard hc hl
    rw [g] at u
    rw [show defend history k xs a x = 0 from g]
    exact center_cover u hr
  apply local_cover _ (by linarith)
  change x.x i = 0
  rcases classify hx with e|⟨j,hj,e⟩
  · exact ((detail e g).2.1.not_ge h).elim
  have u : D.d j i ≤ D.d j 0 := by rw [e] at h; exact h
  rw [D.symm j 0,center hj] at u
  by_cases he : j = i
  · rw [e,he]; exact D.self _
  rw [apart hj g he] at u
  linarith

theorem normal_rows (hk : 0 < k) (hn : xs.length ≤ k) (hu : Allowed fivePoints xs)
    (hl : l ∈ (supply k).free (run (defend history k) xs)) :
    Rows D (rate history k) l xs (run (defend history k) xs) := by
  induction xs with
  | nil => trivial
  | cons y xs ih =>
    rw [run] at hl
    obtain ⟨hy,hs⟩ := allowed_cons.mp hu
    rw [run,Rows]
    exact ⟨normal hy (available hk (by simpa using hn)) (earlier hl),
      ih (by simp at hn; omega) hs (earlier hl)⟩

theorem flat (hk : 0 < k) (hn : xs.length ≤ k) (hu : Allowed fivePoints xs)
    (h : ∀ i ∈ run (defend history k) xs, (0 : Fin 3) = i) :
    (∀ z ∈ xs, Interior z) ∧ cost xs (run (defend history k) xs) = mass xs := by
  induction xs with
  | nil => exact ⟨by simp,rfl⟩
  | cons y xs ih =>
    rw [run,List.forall_mem_cons] at h
    obtain ⟨hy,hs⟩ := allowed_cons.mp hu
    obtain ⟨g,u⟩ := ih (by simp at hn; omega) hs h.2
    rw [run,cost,← h.1,u,mass]
    refine ⟨List.forall_mem_cons.mpr ⟨?_,g⟩,rfl⟩
    rcases classify hy with e|⟨j,hj,e⟩
    · exact e
    have hf : j ∈ (supply k).free (run (defend history k) xs) := by
      rw [Supply.mem_free,List.count_eq_zero.mpr (fun v ↦ hj (h.2 _ v).symm)]
      exact (supply k).pos _
    have d := standard (b := history) (xs := xs) (x := y)
      (available hk (by simpa using hn)) hf
    rw [← h.1,e] at d
    exact ((D.pos j 0 hj).not_ge (d.trans_eq (D.self j))).elim

private theorem last_pair (hk : 0 < k) (hn : xs.length = k)
    (hu : Allowed fivePoints (y::xs))
    (hl : l ∈ (supply k).free (run (defend history k) (y::xs))) :
    Rows D (rate history k) l (y::xs) (run (defend history k) (y::xs)) ∨
    (∀ z ∈ y::xs, Interior z) ∧ cost xs (run (defend history k) xs) = mass xs ∧
      defend history k xs (run (defend history k) xs) y = choose history xs y ∧
      l ≠ 0 ∧ choose history xs y ≠ l := by
  let a := run (defend history k) xs
  have ha : a.length = k := (run_length _ _).trans hn
  rw [run] at hl
  obtain ⟨hy,hs⟩ := allowed_cons.mp hu
  have old := normal_rows hk hn.le hs (earlier hl)
  by_cases hc : 0 ∈ (supply k).free a
  · left
    rw [run,Rows]
    exact ⟨normal hy hc (earlier hl),old⟩
  obtain ⟨hz,hf⟩ := after hk hc ha.le
  by_cases e : Interior y
  · right
    obtain ⟨h,g⟩ := flat hk hn.le hs (List.count_eq_length.mp hz)
    have eq : defend history k xs a y = choose history xs y := ite_eq_left ⟨hf,e⟩
    refine ⟨List.forall_mem_cons.mpr ⟨e,h⟩,g,eq,fun d ↦ hc (d ▸ earlier hl),?_⟩
    intro d
    have f : l ∈ (supply k).free (defend history k xs a y :: a) := hl
    have l0 : l ≠ 0 := fun u ↦ hc (u ▸ earlier hl)
    rw [Supply.mem_free,eq,d,List.count_cons_self,cap hk,ite_eq_right l0] at f
    omega
  obtain ⟨j,hj,g⟩ := (classify hy).resolve_left e
  have hj' : j ∈ (supply k).free a := by
    rw [hf,mem_insert,mem_singleton]
    exact endpoints hj
  have u := usual (b := history) (x := y) (xs := xs) (fun v ↦ e v.2) hj'
  have h : y.x j = 0 := by rw [g]; exact D.self _
  left
  rw [run,Rows]
  exact ⟨local_cover (le_antisymm (u.trans_eq h) (y.nonneg _))
    (by linarith [rate_ge history k]) _,old⟩

/-- Full causal defense, including every stopping prefix. -/
theorem upper (hk : 0 < k) (history : Bool) :
    Wins (supply k) fivePoints (defend history k) (rate history k) := by
  apply of_full homes (legal history k)
  intro word hs hn b hb hf
  have len := hn.trans (total hk)
  obtain _|⟨z,word⟩ := word
  · simp at len
  obtain _|⟨y,xs⟩ := word
  · simp at len
  have hx : xs.length = k := by simp at len; omega
  have hr := legal history k _ hn.le
  let l := defend history k (y::xs) (run (defend history k) (y::xs)) z
  have h := hr l
  change (l :: run (defend history k) (y::xs)).count l ≤ _ at h
  rw [List.count_cons_self] at h
  have hl : l ∈ (supply k).free (run (defend history k) (y::xs)) := Supply.mem_free.mpr h
  rcases last_pair hk hx (allowed_cons.mp hs).2 hl with g|⟨g,u,e,h0,ne⟩
  · apply cancel (k := l) _ hr hf ((run_length _ _).trans hn) hb hn
    rw [run,Rows]
    exact ⟨last_covers (by linarith [rate_ge history k]) l _,g⟩
  cases b with
  | nil => simp at hb
  | cons j b =>
    change cost _ (l :: run (defend history k) (y::xs)) ≤ _
    rw [run,cost,cost,u]
    exact special hk hx g e h0 (e ▸ ne) z hf (by simpa using hb)

end OnlineTransportation.Game.Five
