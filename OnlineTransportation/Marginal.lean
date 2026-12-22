module

public import OnlineTransportation.TariffInterval

/-!
# Realization of nondecreasing marginal charges

The site bill uses the initial segment of marginal charges of length equal to
the load. Equal-price copies can be taken in any order.
`realization` identifies the actual bill and `convex` proves the support bound.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Priced
open Function Finset

variable {m n : ℕ} {c : Supply m} {X : Type*} {x : Fin n → X}
  {a : Fin n → Slot c} {p : Policy X c} {E : Menu X m}
  {J : Finset (Fin m)}
variable (T : Tariff X c)

/-- Number of occurrences sent to a site. -/
def load (a : Fin n → Slot c) (j : Fin m) := #{r | (a r).1 = j}

/-- All labels of a single site in the occupied image. -/
def fiber (A : Finset (Slot c)) (j : Fin m) := A.filter fun i ↦ i.1 = j

/-- Initial segment of a site's marginal schedule. -/
def initial (c : Supply m) (j : Fin m) (q : ℕ) : Finset (Slot c) :=
  (univ.filter fun l : Fin (c.cap j) ↦ l.val < q).image (Sigma.mk j)

/-- Transportation plus cumulative site charges at actual loads. -/
def bill (x : Fin n → X) (a : Fin n → Slot c) :=
  (∑ r, T.h (x r) (a r).1) + ∑ j, ∑ i ∈ initial c j (load a j), T.w i

/-- No dearer copy has been taken while a cheaper copy remains available. -/
def Sorted (A : Finset (Slot c)) :=
  ∀ i ∈ A, ∀ k ∉ A, i.1 = k.1 → T.w i ≤ T.w k

/-- Optimality for true site charges. -/
def BilledOptimal (x : Fin n → X) (a : Fin n → Slot c) :=
  Injective a ∧ ∀ b : Fin n → Slot c, Injective b → bill T x a ≤ bill T x b

theorem load_eq (ha : Injective a) (j : Fin m) :
    load a j = (fiber (used a) j).card := by
  rw [fiber, used, filter_image, card_image_of_injective _ ha]
  rfl

theorem fiber_sub (A : Finset (Slot c)) (j : Fin m) :
    fiber A j ⊆ univ.image (fun l : Fin (c.cap j) ↦ (⟨j,l⟩ : Slot c)) := by
  rintro ⟨k,l⟩ hi
  have e : k = j := (mem_filter.mp hi).2
  subst j
  exact mem_image_of_mem _ (mem_univ _)

/-- A labelled injection respects every site capacity. -/
theorem capacity (ha : Injective a) (j : Fin m) : load a j ≤ c.cap j := by
  rw [load_eq ha]
  exact (card_le_card (fiber_sub _ _)).trans (card_image_le.trans (card_fin _).le)

theorem initial_card (j : Fin m) {q : ℕ} (h : q ≤ c.cap j) : (initial c j q).card = q := by
  rw [initial, card_image_of_injective _ (by intro i k e; simpa using e)]
  rcases h.eq_or_lt with rfl | h
  · simp
  · rw [show (univ.filter fun l : Fin (c.cap j) ↦ l.val < q) = Iio (⟨q,h⟩ : Fin (c.cap j))
      by ext; simp [Fin.lt_def]]
    exact Fin.card_Iio _

theorem mem_initial (j : Fin m) (q : ℕ) (i : Slot c) :
    i ∈ initial c j q ↔ i.1 = j ∧ i.2.val < q := by
  constructor
  · intro h
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    exact ⟨rfl,(mem_filter.mp hl).2⟩
  · rintro ⟨rfl,h⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)

private theorem equal_sum {A B : Finset (Slot c)} (h : A.card = B.card)
    (hc : ∀ i ∈ A \ B, ∀ k ∈ B \ A, T.w i = T.w k) :
    ∑ i ∈ A, T.w i = ∑ i ∈ B, T.w i := by
  let e : ↥(A \ B) ≃ ↥(B \ A) := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_coe] using card_sdiff_comm h)
  have u : ∑ i ∈ A \ B, T.w i = ∑ i ∈ B \ A, T.w i := by
    rw [← sum_attach, ← sum_attach (B \ A)]
    exact Fintype.sum_equiv e _ _ fun i ↦ hc i i.2 _ (e i).2
  have v := sum_sdiff (f := T.w) (inter_subset_left (s₁ := A) (s₂ := B))
  have w := sum_sdiff (f := T.w) (inter_subset_left (s₁ := B) (s₂ := A))
  rw [show A \ (A ∩ B) = A \ B by ext; simp] at v
  rw [show B \ (B ∩ A) = B \ A by ext; simp] at w
  rw [inter_comm B] at w
  linarith

theorem base_eq (ha : Injective a) : base T x a =
    (∑ r, T.h (x r) (a r).1) + ∑ i ∈ used a, T.w i := by
  simp only [base, edge, sum_add_distrib, used, sum_image ha.injOn]

theorem sorted_bill (ha : Injective a) (hs : Sorted T (used a)) :
    base T x a = bill T x a := by
  rw [base_eq T ha, bill, ← sum_fiberwise (used a) Sigma.fst T.w]
  congr 1
  refine sum_congr rfl fun j _ ↦ equal_sum T ?_ ?_
  · rw [initial_card j (capacity ha j), load_eq ha]
    rfl
  intro i hi k hk
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  obtain ⟨hu,hj⟩ := mem_filter.mp hi
  obtain ⟨hk,hv⟩ := mem_sdiff.mp hk
  obtain ⟨he,hl⟩ := (mem_initial _ _ _).mp hk
  refine (hs i hu k (fun g ↦ hv (mem_filter.mpr ⟨g,he⟩)) (hj.trans he.symm)).antisymm ?_
  have h : k.2.val ≤ i.2.val := hl.le.trans (le_of_not_gt fun g ↦
    hn ((mem_initial _ _ _).mpr ⟨hj,g⟩))
  obtain ⟨u,i⟩ := i
  obtain ⟨v,k⟩ := k
  change u = j at hj
  change v = j at he
  subst u v
  exact T.mono j h

/-- Transpose two copies while keeping every site decision fixed. -/
theorem replace_copy (ha : Injective a) {i k : Slot c} {A : Finset (Slot c)}
    (hi : i ∉ A) (hk : k ∉ A) (he : i.1 = k.1) (hu : used a = insert i A) (x : Fin n → X) :
    ∃ b : Fin n → Slot c, Injective b ∧ used b = insert k A ∧
      (∀ r, (b r).1 = (a r).1) ∧ base T x b + T.w i = base T x a + T.w k := by
  let b := Equiv.swap i k ∘ a
  have hb : Injective b := (Equiv.swap i k).injective.comp ha
  have u : used b = insert k A := by
    rw [show used b = (used a).image (Equiv.swap i k) by rw [used, used, image_image],
      hu, image_insert, Equiv.swap_apply_left]
    congr 1
    refine Eq.trans ?_ (image_id (s := A))
    apply image_congr
    intro r hr
    exact Equiv.swap_apply_of_ne_of_ne (fun e ↦ hi (e ▸ hr)) (fun e ↦ hk (e ▸ hr))
  have h r : (b r).1 = (a r).1 := by
    by_cases g : a r = i
    · simp [b,g,he]
    by_cases f : a r = k
    · simp [b,f,he]
    simp [b,Equiv.swap_apply_of_ne_of_ne g f]
  refine ⟨b,hb,u,h,?_⟩
  rw [base_eq T hb,base_eq T ha,u,hu,sum_insert hi,sum_insert hk]
  simp only [h]
  ring

/-- Relabel an arbitrary comparison without changing its sites. -/
theorem realize (x : Fin n → X) (ha : Injective a) :
    ∃ b : Fin n → Slot c, Injective b ∧ support b = support a ∧
      base T x b = bill T x a ∧ bill T x a ≤ base T x a := by
  obtain ⟨b,⟨hb,h⟩,_,lo⟩ := attain (base T x)
    (s := {b | Injective b ∧ ∀ r, (b r).1 = (a r).1}) ⟨a,ha,fun _ ↦ rfl⟩
  have hs : Sorted T (used b) := by
    intro i hi k hk e
    obtain ⟨u,hu,_,he,g⟩ := replace_copy T hb (notMem_erase i (used b))
      (fun h ↦ hk (mem_of_mem_erase h)) e (insert_erase hi).symm x
    have d := lo u ⟨hu, fun r ↦ (he r).trans (h r)⟩
    linarith
  have eq : base T x b = bill T x a := by
    rw [sorted_bill T hb hs]
    simp only [bill,load,h]
  refine ⟨b,hb,?_,eq,eq.ge.trans (lo a ⟨ha,fun _ ↦ rfl⟩)⟩
  simp only [support, used, image_image, comp_def, h]

theorem bill_le (ha : Injective a) : bill T x a ≤ base T x a := by
  obtain ⟨_,_,_,_,h⟩ := realize T x ha
  exact h

/-- Each chosen label is cheapest among the free copies at its own site. -/
theorem cheaper (hp : Rule T E p) (hn : n < c.total) (y : X)
    (k : Slot c) (hk : k ∉ used (run p x)) (he : (p n x (run p x) y).1 = k.1) :
    T.w (p n x (run p x) y) ≤ T.w k := by
  let i := p n x (run p x) y
  let A := used (run p x)
  obtain ⟨hi,hj,h⟩ := hp x hn y
  have hmin := h k hk (he ▸ hj)
  obtain ⟨M,hM,hu,e⟩ := attain_work T (push y x) (inj_push.mpr ⟨hi,hp.legal x hn.le⟩)
  rw [used_push] at hu e
  obtain ⟨b,hb,u,_,g⟩ := replace_copy T hM hi hk he hu (push y x)
  have w := work_le T (x := push y x) hb
  rw [u] at w
  simp only [bid, edge, he] at hmin
  by_contra! bad
  have d : work T (push y x) (insert k A) ≤ work T (push y x) (insert i A) := by
    unfold i A
    linarith only [bad,e,g,w]
  unfold i A at d
  linarith only [bad,hmin,mul_le_mul_of_nonneg_left d (alpha_pos T)]

theorem ordered (hp : Rule T E p) (hn : n ≤ c.total) : Sorted T (used (run p x)) := by
  induction x using Fin.consInduction with
  | elim0 => simp [Sorted,used]
  | cons y x ih =>
    rw [run_push,used_push]
    intro i hi k hk he
    have hf := fun h ↦ hk (mem_insert_of_mem h)
    rcases mem_insert.mp hi with rfl | h
    · exact cheaper T hp hn y k hf he
    exact ih (Nat.le_of_succ_le hn) i h k hf he

/-- Actual cumulative charges for arbitrary ties and menus. -/
theorem realization (hp : Rule T E p) (hn : n ≤ c.total) :
    Injective (run p x) ∧ base T x (run p x) = bill T x (run p x) :=
  ⟨hp.legal _ hn, sorted_bill T (hp.legal _ hn) (ordered T hp hn)⟩

/-- Every optimal support, with the coefficient evaluated in the reals. -/
theorem convex (hp : Rule T all p) (hn : n ≤ c.total) (ha : BilledOptimal T x a) :
    bill T x (run p x) ≤ (1 + ((support a).card - 1 : ℝ)*(T.α+1)) * bill T x a := by
  obtain ⟨b,hb,hs,hb',_⟩ := realize T x ha.1
  have h := whole T hp (x := x) hb
  rw [D,hs,hb',(realization T hp hn).2] at h
  obtain ⟨M,hM,_,he⟩ := attain_work T x (hp.legal x hn)
  have d := (ha.2 M hM).trans (bill_le T hM)
  rw [he] at d
  linarith only [h,mul_le_mul_of_nonneg_left d (alpha_pos T)]

/-- The optimum is attained for the true load charges. -/
theorem billed_optimal (x : Fin n → X) (hn : n ≤ c.total) :
    ∃ a : Fin n → Slot c, BilledOptimal T x a := by
  obtain ⟨a,h,_,l⟩ := attain (bill T x) (s := {b | Injective b}) (feasible hn)
  exact ⟨a,h,l⟩

end OnlineTransportation.WFA.Priced
