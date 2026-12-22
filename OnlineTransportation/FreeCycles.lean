module

public import OnlineTransportation.Model

/-!
# From ordered cycle inequalities to prefix bounds
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation
open Finset

variable {m : ℕ} {D : Sites m}

/-- The remaining heads at the time of i, including i. -/
def future (s : Finset (Fin m)) (t : Fin m → ℕ) (i : Fin m) :=
  s.filter fun j ↦ t i ≤ t j

/-- A charge indexed by the free set, online destination and offline destination. -/
abbrev Charge (m : ℕ) := Finset (Fin m) → Fin m → Fin m → ℝ

/-- An ordered test may include several disjoint cycles and loops. -/
def Ordered (A : Charge m) : Prop :=
  ∀ (s : Finset (Fin m)) (p : Fin m → Fin m) (t : Fin m → ℕ),
    s.image p = s → Set.InjOn t s → ∑ i ∈ s, A (future s t i) i (p i) ≤ 0

/-- Enlarging the free set can only reduce the charge. -/
def Decreasing (A : Charge m) : Prop :=
  ∀ ⦃s u⦄, s ⊆ u → ∀ i ∈ s, ∀ j, A u i j ≤ A s i j

/-- Row coverage at every request and for every comparator. -/
def Covers (A : Charge m) (r : Rule D) (R : ℝ) : Prop :=
  ∀ F h x j, x.x (r.pick F h x) - R * x.x j ≤ A F (r.pick F h x) j

/-- Finite functional graph extraction, also used on the graph of failing rows. -/
theorem closed_image {α : Type*} [DecidableEq α] {u : Finset α}
    (hu : u.Nonempty) (f : α → α) (hf : ∀ i ∈ u, f i ∈ u) :
    ∃ s ⊆ u, s.Nonempty ∧ s.image f = s := by
  classical
  let v := u.powerset.filter fun s ↦ s.Nonempty ∧ s.image f ⊆ s
  have hn : v.Nonempty :=
    ⟨u, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hu, image_subset_iff.mpr hf⟩⟩
  obtain ⟨s, hs, hmin⟩ := v.exists_min_image card hn
  obtain ⟨h, hne, hi⟩ := mem_filter.mp hs
  have hsu := mem_powerset.mp h
  have hm : s.image f ∈ v := mem_filter.mpr
    ⟨mem_powerset.mpr (hi.trans hsu), hne.image _, image_mono f hi⟩
  exact ⟨s, hsu, hne, eq_of_subset_of_card_le hi (hmin _ hm)⟩

theorem perm_sum {s : Finset (Fin m)} {p : Fin m → Fin m} (hp : s.image p = s)
    {M : Type*} [AddCommMonoid M] (f : Fin m → M) :
    ∑ i ∈ s, f (p i) = ∑ i ∈ s, f i := by
  exact (sum_image (f := f) (injOn_of_card_image_eq (congrArg card hp))).symm.trans
    (congrArg (fun a ↦ ∑ i ∈ a, f i) hp)

private structure Event (m : ℕ) where
  dst : Fin m
  src : Fin m
  free : Finset (Fin m)
  excess : ℝ

private def hits (i j : Fin m) : ℕ := if j = i then 1 else 0

private def Balanced (e : ℕ → Event m) (u : Finset ℕ) : Prop :=
  ∀ i, ∑ k ∈ u, hits i (e k).dst = ∑ k ∈ u, hits i (e k).src

private theorem has_dst {e : ℕ → Event m} {u : Finset ℕ} (hb : Balanced e u)
    {k : ℕ} (hk : k ∈ u) : (e k).src ∈ u.image (fun j ↦ (e j).dst) := by
  by_contra h
  have hz : ∑ j ∈ u, hits (e k).src (e j).dst = 0 := by
    apply sum_eq_zero
    exact fun j hj ↦ ite_eq_right fun he ↦ h (mem_image.mpr ⟨j, hj, he⟩)
  rw [hb] at hz
  have hle := single_le_sum (f := fun j ↦ hits (e k).src (e j).src)
    (fun _ _ ↦ Nat.zero_le _) hk
  simp [hits] at hz hle
  grind

/-- Extract actual edge occurrences. Removing them preserves balance even at repeated sites. -/
private theorem extract {e : ℕ → Event m} {u : Finset ℕ} (hb : Balanced e u)
    (hn : u.Nonempty) :
    ∃ (s : Finset (Fin m)) (t : Fin m → ℕ), s.Nonempty ∧ s.image t ⊆ u ∧
      (∀ i ∈ s, (e (t i)).dst = i) ∧ s.image (fun i ↦ (e (t i)).src) = s := by
  classical
  let v := u.image fun k ↦ (e k).dst
  have hex (i : Fin m) : ∃ k, i ∈ v → k ∈ u ∧ (e k).dst = i := by
    by_cases hi : i ∈ v
    · obtain ⟨k, hk, he⟩ := mem_image.mp hi
      exact ⟨k, fun _ ↦ ⟨hk, he⟩⟩
    exact ⟨0, fun h ↦ False.elim (hi h)⟩
  choose t ht using hex
  obtain ⟨s, hs, hne, h⟩ := closed_image (show v.Nonempty from hn.image _)
    (fun i ↦ (e (t i)).src) (fun i hi ↦ has_dst hb (ht i hi).1)
  exact ⟨s, t, hne, image_subset_iff.mpr fun i hi ↦ (ht i (hs hi)).1,
    fun i hi ↦ (ht i (hs hi)).2, h⟩

private theorem decompose {A : Charge m} (ho : Ordered A) (hd : Decreasing A)
    (e : ℕ → Event m) (u : Finset ℕ) (hb : Balanced e u)
    (hf : ∀ k ∈ u, ∀ l ∈ u, k ≤ l → (e l).dst ∈ (e k).free)
    (hx : ∀ k ∈ u, (e k).excess ≤ A (e k).free (e k).dst (e k).src) :
    ∑ k ∈ u, (e k).excess ≤ 0 := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    rcases u.eq_empty_or_nonempty with rfl | hn
    · simp
    obtain ⟨s, t, hs, hu, he, hp⟩ := extract hb hn
    have ht : Set.InjOn t s := fun i hi j hj hij ↦ by rw [← he i hi, hij, he j hj]
    have hm (i) (hi : i ∈ s) := hu (mem_image_of_mem t hi)
    have hr : Balanced e (u \ s.image t) := by
      intro i
      apply Nat.add_right_cancel (m := ∑ k ∈ s.image t, hits i (e k).dst)
      rw [sum_sdiff hu, hb]
      conv_rhs =>
        rhs
        rw [sum_image ht, sum_congr rfl (fun j hj ↦ congrArg (hits i) (he j hj)),
          ← perm_sum hp (hits i)]
      rw [← sum_image (f := fun k ↦ hits i (e k).src) ht, sum_sdiff hu]
    have hr' := ih _ (sdiff_ssubset hu (hs.image _)) hr
      (fun k hk l hl ↦ hf k (sdiff_subset hk) l (sdiff_subset hl))
      (fun k hk ↦ hx k (sdiff_subset hk))
    rw [← sum_sdiff hu, sum_image ht]
    refine add_nonpos hr' ((sum_le_sum ?_).trans (ho s _ t hp ht))
    intro i hi
    have hsub : future s t i ⊆ (e (t i)).free := by
      intro j hj
      obtain ⟨hj, hij⟩ := mem_filter.mp hj
      rw [← he j hj]
      exact hf _ (hm i hi) _ (hm j hj) hij
    have h := hx _ (hm i hi)
    rw [he i hi] at h
    exact h.trans (hd hsub i (mem_filter.mpr ⟨hi, le_rfl⟩) _)

variable [NeZero m] {R : ℝ} {A : Charge m} {r : Rule D}

private def record (c : Supply m) (r : Rule D) (R : ℝ) :
    List (Request D) → List (Fin m) → ℕ → Event m
  | x :: xs, j :: a, k =>
    if k = xs.length then
      let b := run (r.policy c) xs
      let i := r.policy c xs b x
      ⟨i, j, c.free b, x.x i - R * x.x j⟩
    else record c r R xs a k
  | _, _, _ => ⟨0, 0, ∅, 0⟩

private theorem recorded (c : Supply m) (hc : Covers A r R)
    (xs : List (Request D)) (a : List (Fin m)) (hl : a.length = xs.length)
    (hn : xs.length ≤ c.total) :
    let b := run (r.policy c) xs
    let e := record c r R xs a
    let u := range xs.length
    (∀ i, ∑ k ∈ u, hits i (e k).dst = b.count i) ∧
    (∀ i, ∑ k ∈ u, hits i (e k).src = a.count i) ∧
    (∑ k ∈ u, (e k).excess) = cost xs b - R * cost xs a ∧
    (∀ k ∈ u, (e k).excess ≤ A (e k).free (e k).dst (e k).src) ∧
    (∀ k ∈ u, c.free b ⊆ (e k).free) ∧
    (∀ k ∈ u, ∀ l ∈ u, k ≤ l → (e l).dst ∈ (e k).free) := by
  induction xs generalizing a with
  | nil => simp [run, cost, List.length_eq_zero_iff.mp hl]
  | cons x xs ih =>
    cases a with
    | nil => simp at hl
    | cons j a =>
      simp only [List.length_cons, Nat.succ.injEq] at hl hn
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih a hl (by omega)
      let b := run (r.policy c) xs
      let i := r.policy c xs b x
      have hne := Supply.available (c := c) (a := b) (by simpa [b])
      have hi : i = r.pick _ hne x := dite_eq_left hne
      have hi' : i ∈ c.free b := hi ▸ r.mem _ hne x
      have hs : c.free (i :: b) ⊆ c.free b := by
        intro v hv
        simp only [Supply.mem_free, List.count_cons] at *
        omega
      let e := record c r R (x :: xs) (j :: a)
      have old (k) (hk : k ∈ range xs.length) : e k = record c r R xs a k := by
        simp [e, record, (mem_range.mp hk).ne]
      have last : e xs.length = ⟨i, j, c.free b, x.x i - R * x.x j⟩ := by
        simp [e, record, b, i]
      have sumOld {M : Type} [AddCommMonoid M] (f : Event m → M) :
          ∑ k ∈ range xs.length, f (e k) =
            ∑ k ∈ range xs.length, f (record c r R xs a k) :=
        sum_congr rfl fun k hk ↦ congrArg f (old k hk)
      dsimp only
      rw [run, List.length_cons]
      rw [show run (r.policy c) xs = b from rfl, show r.policy c xs b x = i from rfl,
        show record c r R (x :: xs) (j :: a) = e from rfl]
      have casesK {k} (h : k ∈ range (xs.length + 1)) : k ∈ range xs.length ∨ k = xs.length :=
        (mem_range_succ_iff.mp h).lt_or_eq.imp_left mem_range.mpr
      refine ⟨fun v ↦ ?_, fun v ↦ ?_, ?_, ?_, ?_, ?_⟩
      · rw [sum_range_succ, sumOld (fun a ↦ hits v a.dst), last, h1]
        simp [hits, List.count_cons, b]
      · rw [sum_range_succ, sumOld (fun a ↦ hits v a.src), last, h2]
        simp [hits, List.count_cons]
      · rw [sum_range_succ, sumOld Event.excess, last, h3, cost, cost]
        dsimp [b]
        ring
      · intro k hk
        rcases (casesK hk) with hk | hk
        · rw [old k hk]
          exact h4 k hk
        · subst k
          rw [last]
          simpa only [hi] using hc _ hne x j
      · intro k hk
        rcases (casesK hk) with hk | hk
        · rw [old k hk]
          exact hs.trans (h5 k hk)
        · subst k
          rw [last]
          exact hs
      · intro k hk l hl hkl
        rcases (casesK hl) with hl | hl
        · have hk' := mem_range.mpr (hkl.trans_lt (mem_range.mp hl))
          rw [old k hk', old l hl]
          exact h6 k hk' l hl hkl
        · subst l
          rw [last]
          rcases (casesK hk) with hk | hk
          · rw [old k hk]
            exact h5 k hk hi'
          · subst k
            rw [last]
            exact hi'

omit [NeZero m] in
/-- Padding with site requests at unassigned offline slots, as in
Harada–Itoh–Miyazaki, Lemma 2.1. The comparator need not be optimal. -/
theorem competitive_of_full (c : Supply m) (p : Policy D) (hp : Legal c p)
    (bound : ∀ xs : List (Request D), xs.length = c.total → ∀ a : List (Fin m),
      a.length = xs.length → c.Fits a → cost xs (run p xs) ≤ R * cost xs a) :
    Competitive c p R := by
  refine ⟨hp, fun xs hn a hl ha ↦ ?_⟩
  induction hd : c.total - xs.length generalizing xs a with
  | zero => exact bound xs (by omega) a hl ha
  | succ k ih =>
    obtain ⟨i, hi⟩ := Supply.available (a := a) (c := c) (by omega)
    have h := ih (D.row i :: xs) (by simp only [List.length_cons]; omega)
      (i :: a) (by simp [hl]) (ha.cons hi) (by simp only [List.length_cons]; omega)
    rw [run, cost, cost] at h
    have h0 : (D.row i).x i = 0 := D.self i
    rw [h0, zero_add] at h
    exact (le_add_of_nonneg_left ((D.row i).nonneg _)).trans h

/-- Sufficient conditions for arbitrary capacities and ambient arrivals. -/
theorem certified (c : Supply m) (ho : Ordered A) (hd : Decreasing A)
    (hc : Covers A r R) : Competitive c (r.policy c) R := by
  refine competitive_of_full c _ (r.legal c) fun xs hn a hl ha ↦ ?_
  obtain ⟨h1, h2, h3, h4, _, h6⟩ := recorded c hc xs a hl hn.le
  have hb : Balanced (record c r R xs a) (range xs.length) := by
    intro i
    rw [h1, h2, ha.full (hl.trans hn), (r.legal c xs hn.le).full ((run_length _ _).trans hn)]
  exact sub_nonpos.mp (h3 ▸ decompose ho hd _ _ hb h6 h4 : cost xs (run (r.policy c) xs) -
    R * cost xs a ≤ 0)

end OnlineTransportation
