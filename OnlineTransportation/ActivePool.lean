module

public import OnlineTransportation.MatchingBound
public import OnlineTransportation.Star

/-!
# Preloading an active set and carrying one unmatched request

Only sites in the chosen support are preloaded. A hole records the effect of
matching a single distinguished request to any one additional column.
`preload` reserves one unused copy at every selected site.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Active
open Function Finset

variable {m n : ℕ} {c : Supply m} {X : Type*} {x : Fin n → X}
  {a : Fin n → Slot c} {p : Policy X c} {J : Finset (Fin m)}
  {v : Fin m → X} {o : X} {A : Finset (Slot c)}

/-- The full labelled pool at the chosen sites. -/
def pool (c : Supply m) (J : Finset (Fin m)) : Finset (Slot c) :=
  univ.filter fun i ↦ i.1 ∈ J

/-- Every unused active label belongs to a different site. -/
def Thin (J : Finset (Fin m)) (A : Finset (Slot c)) :=
  Set.InjOn (fun i : Slot c ↦ i.1) (↑(pool c J \ A))

/-- A step property independent of any future requests. -/
abbrev Test (X : Type*) := ∀ {n : ℕ}, (Fin n → X) → X → Prop

/-- Check the property throughout the word. -/
def Throughout (H : Test X) {n : ℕ} (x : Fin n → X) :=
  Fin.consInduction (motive := fun {_} _ ↦ Prop) True (fun y z ok ↦ H z y ∧ ok) x

/-- Every request in the preload is served at its own active site. -/
def Local (v : Fin m → X) (J : Finset (Fin m)) (p : Policy X c) (x : Fin n → X) :=
  ∀ r, x r = v (run p x r).1 ∧ (run p x r).1 ∈ J

/-- Exactly one extra request o besides the points in the labelled set A. -/
structure Hole (v : Fin m → X) (o : X) (x : Fin n → X) (A : Finset (Slot c)) : Prop where
  card : A.card + 1 = n
  matchable : ∀ i ∉ A, ∃ b : Fin n → Slot c, Injective b ∧ used b = insert i A ∧
    ∀ f : X → Slot c → ℝ, (∑ r, f (x r) (b r)) = f o i + ∑ k ∈ A, f (v k.1) k

@[simp] theorem mem_pool {i : Slot c} : i ∈ pool c J ↔ i.1 ∈ J := by simp [pool]

theorem pool_sites (c : Supply m) (J : Finset (Fin m)) :
    (pool c J).image Sigma.fst = J := by
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_pool.mp hi
  intro h
  exact mem_image.mpr ⟨⟨j,0,c.pos j⟩,mem_pool.mpr h,rfl⟩

theorem enough (c : Supply m) (J : Finset (Fin m)) : J.card ≤ (pool c J).card := by
  exact (congrArg card (pool_sites c J)).ge.trans card_image_le

theorem total (c : Supply m) (J : Finset (Fin m)) : (pool c J).card ≤ c.total :=
  (card_le_univ _).trans_eq (card_slot c)

theorem supported (ha : Injective a) (hn : n = (pool c J).card)
    (hs : ∀ r, (a r).1 ∈ J) : used a = pool c J ∧ support a = J := by
  have sub : used a ⊆ pool c J := by
    intro i hi
    obtain ⟨r,rfl⟩ := mem_used.mp hi
    exact mem_pool.mpr (hs r)
  have e := eq_of_subset_of_card_le sub ((used_card ha).trans hn).ge
  exact ⟨e,by rw [support,e,pool_sites]⟩

theorem fresh (hp : Legal p) (hn : n < c.total) (y : X) :
    p n x (run p x) y ∉ used (run p x) := by
  have h := hp (push y x) hn
  rw [run_push] at h
  exact (inj_push.mp h).1

theorem throughout {H : Test X} {y : X} :
    Throughout H (push y x) ↔ H x y ∧ Throughout H x := by
  simp [Throughout,push,Fin.consInduction]

theorem local_sub (h : Local v J p x) : used (run p x) ⊆ pool c J := by
  intro i hi
  obtain ⟨r,rfl⟩ := mem_used.mp hi
  exact mem_pool.mpr (h r).2

/-- Leave exactly one unused copy at each active site, none used elsewhere. -/
theorem preload (hp : Legal p) (v : Fin m → X) (J : Finset (Fin m)) (H : Test X)
    (step : ∀ {n} (x : Fin n → X), n < c.total → Local v J p x →
      ∀ i : Slot c, i.1 ∈ J → i ∉ used (run p x) →
        (∀ j ∈ J, ∃ b ∉ insert i (used (run p x)), b.1 = j) →
        (p n x (run p x) (v i.1)).1 = i.1 ∧ H x (v i.1)) :
    ∃ (n : ℕ) (x : Fin n → X), n + J.card = (pool c J).card ∧ Local v J p x ∧
      Throughout H x ∧ Thin J (used (run p x)) ∧
      ∀ j ∈ J, ∃ i ∉ used (run p x), i.1 = j := by
  have aux (q : ℕ) (h : q + J.card ≤ (pool c J).card) :
      ∃ x : Fin q → X, Local v J p x ∧ Throughout H x ∧
        ∀ j ∈ J, ∃ i ∉ used (run p x), i.1 = j := by
    induction q with
    | zero =>
      exact ⟨Fin.elim0,fun r ↦ r.elim0,trivial,
        fun j _ ↦ ⟨⟨j,0,c.pos j⟩,by simp [used],rfl⟩⟩
    | succ q ih =>
      obtain ⟨x,hx,ht,hf⟩ := ih (by omega)
      have hn : q < c.total := by have := total c J; omega
      let A := used (run p x)
      have u : J.card < (pool c J \ A).card := by
        rw [card_sdiff_of_subset (local_sub hx), used_card (hp x hn.le)]
        omega
      obtain ⟨i,hi,k,hk,g,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to u
        (f := Sigma.fst) (fun i hi ↦ mem_pool.mp (mem_sdiff.mp hi).1)
      have spare : ∀ j ∈ J, ∃ b ∉ insert i A, b.1 = j := by
        intro j hj
        by_cases he : j = i.1
        · exact ⟨k,mem_insert.not.mpr (not_or.mpr
            ⟨g.symm,(mem_sdiff.mp hk).2⟩),e.symm.trans he.symm⟩
        obtain ⟨l,hl,el⟩ := hf j hj
        have ne : l ≠ i := fun h ↦ he (el.symm.trans (congrArg Sigma.fst h))
        exact ⟨l,mem_insert.not.mpr (not_or.mpr ⟨ne,hl⟩),el⟩
      obtain ⟨h1,h2⟩ := step x hn hx i (mem_pool.mp (mem_sdiff.mp hi).1)
        (mem_sdiff.mp hi).2 spare
      let b := p q x (run p x) (v i.1)
      refine ⟨push (v i.1) x,?_,throughout.mpr ⟨h2,ht⟩,?_⟩
      · unfold Local
        rw [run_push]
        simpa only [Local,Fin.forall_fin_succ,push,Fin.cons_zero,Fin.cons_succ,h1,true_and] using
          And.intro (mem_pool.mp (mem_sdiff.mp hi).1) hx
      rw [run_push,used_push]
      intro j hj
      by_cases he : j = i.1
      · by_cases eb : i = b
        · exact ⟨k,mem_insert.not.mpr (not_or.mpr
            ⟨fun h ↦ g (eb.trans h.symm),(mem_sdiff.mp hk).2⟩),e.symm.trans he.symm⟩
        exact ⟨i,mem_insert.not.mpr (not_or.mpr ⟨eb,(mem_sdiff.mp hi).2⟩),he.symm⟩
      obtain ⟨l,hl,el⟩ := hf j hj
      have ne : l ≠ b := fun h ↦ he (el.symm.trans ((congrArg Sigma.fst h).trans h1))
      exact ⟨l,mem_insert.not.mpr (not_or.mpr ⟨ne,hl⟩),el⟩
  have eq := Nat.sub_add_cancel (enough c J)
  obtain ⟨x,hx,ht,hf⟩ := aux _ eq.le
  refine ⟨_,x,eq,hx,ht,?_,hf⟩
  have hn := total c J
  have e : (pool c J \ used (run p x)).image Sigma.fst = J := by
    ext j
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_pool.mp (mem_sdiff.mp hi).1
    intro h
    obtain ⟨i,hi,rfl⟩ := hf j h
    exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_pool.mpr h,hi⟩,rfl⟩
  unfold Thin
  apply card_image_iff.mp
  rw [e,card_sdiff_of_subset (local_sub hx),used_card (hp x (by omega))]
  omega

theorem start (o : X) (hp : Injective (run p x)) (hx : Local v J p x) :
    Hole v o (push o x) (used (run p x)) := by
  refine ⟨by rw [used_card hp],fun i hi ↦
    ⟨push i (run p x),inj_push.mpr ⟨hi,hp⟩,used_push _ _,?_⟩⟩
  intro f
  rw [Fin.sum_univ_succ,used,sum_image hp.injOn]
  simp only [push,Fin.cons_zero,Fin.cons_succ,fun r ↦ (hx r).1]

theorem Hole.extend (h : Hole v o x A) {i : Slot c} (hi : i ∉ A) :
    Hole v o (push (v i.1) x) (insert i A) := by
  refine ⟨by rw [card_insert_of_notMem hi,h.card],?_⟩
  intro k hk
  rw [mem_insert,not_or] at hk
  obtain ⟨b,hb,hu,hf⟩ := h.matchable k hk.2
  refine ⟨push i b,inj_push.mpr ⟨?_,hb⟩,by rw [used_push,hu,insert_comm],?_⟩
  · rw [hu,mem_insert,not_or]
    exact ⟨Ne.symm hk.1,hi⟩
  intro f
  rw [Fin.sum_univ_succ,sum_insert hi]
  simp only [push,Fin.cons_zero,Fin.cons_succ,hf]
  ring

end OnlineTransportation.WFA.Active
