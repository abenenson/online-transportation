module

public import OnlineTransportation.ActivePool

/-!
# A center chase of prescribed support

After leaving the active arms the adversary finishes locally. Every optimum
uses the whole active pool even in this branch.
`lower` separates this case from failure on the preload alone.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Active
open Function Finset

variable {m n : ℕ} {c : Supply m} {X : Type*} {x : Fin n → X}
  {a : Fin n → Slot c} {p : Policy X c} {J : Finset (Fin m)}
  {v : Fin m → X} {o : X} {A : Finset (Slot c)}
  {h : X → Fin m → ℝ} {τ : ℝ}

/-- Cost in a row matrix. -/
def pay (h : X → Fin m → ℝ) (x : Fin n → X) (a : Fin n → Slot c) :=
  ∑ r, h (x r) (a r).1

/-- Unrestricted optimum. -/
def Shape (h : X → Fin m → ℝ) (x : Fin n → X) (a : Fin n → Slot c) :=
  Injective a ∧ ∀ b : Fin n → Slot c, Injective b → pay h x a ≤ pay h x b

/-- Failure during the active preload, with a copy still reserved at every active site. -/
def Broken (v : Fin m → X) (J : Finset (Fin m)) (h : X → Fin m → ℝ) (p : Policy X c) :=
  ∃ (n : ℕ) (x : Fin n → X) (a : Fin n → Slot c), n ≤ c.total ∧ Shape h x a ∧
    pay h x a = 0 ∧ 0 < pay h x (run p x) ∧
    (∀ r, x r = v (a r).1 ∧ (a r).1 ∈ J) ∧ ∀ j ∈ J, ∃ i ∉ used a, i.1 = j

/-- A full active word of optimum cost one with the same support for all optima. -/
def Witness (v : Fin m → X) (o : X) (h : X → Fin m → ℝ) (J : Finset (Fin m))
    (p : Policy X c) (R : ℝ) :=
  ∃ (n : ℕ) (x : Fin n → X), n = (pool c J).card ∧ n ≤ c.total ∧
    (∀ r, x r = o ∨ ∃ j ∈ J, x r = v j) ∧
    (∃ a : Fin n → Slot c, Shape h x a) ∧
    (∀ a : Fin n → Slot c, Shape h x a → pay h x a = 1 ∧ support a = J) ∧
    pay h x (run p x) = R

/-- Target ratio when a leaf-to-leaf move costs τ. -/
def rate (J : Finset (Fin m)) (τ : ℝ) := 1 + (J.card - 1 : ℝ) * τ

/-- Sufficient cost conditions for the chase. -/
structure Chase (v : Fin m → X) (o : X) (h : X → Fin m → ℝ)
    (J : Finset (Fin m)) (τ : ℝ) : Prop where
  pos : ∀ x i, 0 ≤ h x i
  home : ∀ j, h (v j) j = 0
  sep : ∀ j k, h (v j) k = 0 → j = k
  root : ∀ j ∈ J, h o j = 1
  move : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → h (v j) k = τ
  out : ∀ k ∉ J, 1 < h o k ∧ rate J τ ≤ h o k ∧
    ∀ j ∈ J, 1 < h (v j) k ∧ rate J τ ≤ h (v j) k

theorem pay_push (i : Slot c) (y : X) :
    pay h (push y x) (push i a) = h y i.1 + pay h x a := by
  simp [pay,push,Fin.sum_univ_succ]

theorem pay_nonneg (g : ∀ y j, 0 ≤ h y j) : 0 ≤ pay h x a :=
  sum_nonneg fun _ _ ↦ g _ _

theorem point_le (g : ∀ y j, 0 ≤ h y j) (r : Fin n) :
    h (x r) (a r).1 ≤ pay h x a :=
  single_le_sum (f := fun s ↦ h (x s) (a s).1) (fun _ _ ↦ g _ _) (mem_univ r)

theorem Thin.insert (ht : Thin J A) (i : Slot c) : Thin J (insert i A) := by
  apply Set.InjOn.mono _ ht
  intro k hk
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,fun h ↦
    (mem_sdiff.mp hk).2 (mem_insert_of_mem h)⟩

private def RunAt (p : Policy X c) (J : Finset (Fin m)) (h : X → Fin m → ℝ)
    (τ : ℝ) (x : Fin n → X) (A : Finset (Slot c)) (t : ℕ) :=
  rate J τ ≤ pay h x (run p x) ∨
    ∃ i ∈ pool c J, i ∉ A ∧ used (run p x) = insert i A ∧
      pay h x (run p x) = 1 + (t:ℝ)*τ

private theorem follow (C : Chase v o h J τ) (hp : Legal p) (hx : Local v J p x)
    (ht : Thin J (used (run p x))) (t : ℕ) (hn : n+t < (pool c J).card) :
    ∃ (ys : Fin (n+t+1) → X) (B : Finset (Slot c)), Hole v o ys B ∧
      B ⊆ pool c J ∧ Thin J B ∧ (∃ r, ys r = o) ∧
      (∀ r, ys r = o ∨ ∃ j ∈ J, ys r = v j) ∧ RunAt p J h τ ys B t := by
  induction t with
  | zero =>
    have hl := hn.trans_le (total c J)
    refine ⟨push o x,used (run p x),start _ (hp x hl.le) hx,local_sub hx,ht,
      ⟨0,rfl⟩,?_,?_⟩
    · rw [Fin.forall_fin_succ]
      exact ⟨Or.inl rfl,fun r ↦ Or.inr ⟨_,(hx r).2,(hx r).1⟩⟩
    let i := p n x (run p x) o
    have eq : pay h x (run p x) = 0 :=
      sum_eq_zero fun r _ ↦ by rw [(hx r).1,C.home]
    unfold RunAt
    rw [run_push,pay_push,eq,add_zero]
    by_cases g : i.1 ∈ J
    · exact Or.inr ⟨i,mem_pool.mpr g,fresh hp hl o,used_push _ _,
        by simpa using C.root _ g⟩
    exact Or.inl (C.out _ g).2.1
  | succ t ih =>
    obtain ⟨ys,B,H,hs,hb,⟨r,hr⟩,hy,g⟩ := ih (by omega)
    obtain ⟨i,hi,hf,step⟩ : ∃ i ∈ pool c J, i ∉ B ∧
        (rate J τ ≤ pay h ys (run p ys) ∨
          used (run p ys) = insert i B ∧ pay h ys (run p ys) = 1 + (t:ℝ)*τ) := by
      rcases g with g | ⟨i,hi,hf,he⟩
      · obtain ⟨i,hi,hf⟩ := exists_mem_notMem_of_card_lt_card
          (show B.card < (pool c J).card by have := H.card; omega)
        exact ⟨i,hi,hf,Or.inl g⟩
      exact ⟨i,hi,hf,Or.inr he⟩
    let y := v i.1
    let u := p _ ys (run p ys) y
    have hj := mem_pool.mp hi
    refine ⟨push y ys,insert i B,H.extend hf,insert_subset hi hs,hb.insert i,
      ⟨r.succ,hr⟩,?_,?_⟩
    · rw [Fin.forall_fin_succ]
      exact ⟨Or.inr ⟨_,hj,rfl⟩,hy⟩
    unfold RunAt
    rw [run_push,pay_push]
    rcases step with step | ⟨he,hc⟩
    · exact Or.inl (step.trans (le_add_of_nonneg_left (C.pos _ _)))
    have hu : u ∉ used (run p ys) := fresh hp (hn.trans_le (total c J)) y
    rw [he] at hu
    by_cases g : u.1 ∈ J
    · have ne : i.1 ≠ u.1 := fun e ↦ hu (mem_insert.mpr (Or.inl
        (hb (mem_sdiff.mpr ⟨mem_pool.mpr g,fun h ↦ hu (mem_insert_of_mem h)⟩)
          (mem_sdiff.mpr ⟨hi,hf⟩) e.symm)))
      refine Or.inr ⟨u,mem_pool.mpr g,hu,by rw [used_push,he]; rfl,?_⟩
      change h y u.1 + pay h ys (run p ys) = _
      rw [hc,show h y u.1 = τ from C.move _ hj _ g ne,Nat.cast_succ]
      ring
    exact Or.inl (((C.out _ g).2.2 _ hj).2.trans
      (le_add_of_nonneg_right (pay_nonneg C.pos)))

/-- Every deterministic policy faces the chase or loses on a home-only prefix. -/
theorem lower (C : Chase v o h J τ) (hj : J.Nonempty) (hp : Legal p) :
    Broken v J h p ∨ ∃ R ≥ rate J τ, Witness v o h J p R := by
  by_cases bad : Broken v J h p
  · exact Or.inl bad
  right
  obtain ⟨n,x,hn,hx,_,ht,_⟩ := preload hp v J (fun _ _ ↦ True) (by
    intro n x hn hx i hj hi spare
    refine ⟨?_,trivial⟩
    have e : pay h x (run p x) = 0 :=
      sum_eq_zero fun r _ ↦ by rw [(hx r).1,C.home]
    have u : pay h (push (v i.1) x) (push i (run p x)) = 0 := by
      rw [pay_push,C.home,e,add_zero]
    by_contra g
    apply bad
    refine ⟨_,_,_,hn,⟨inj_push.mpr ⟨hi,hp x hn.le⟩,fun _ _ ↦
      u.le.trans (pay_nonneg C.pos)⟩,u,?_,?_,?_⟩
    · rw [run_push,pay_push,e,add_zero]
      exact lt_of_le_of_ne (C.pos _ _) fun d ↦ g (C.sep _ _ d.symm).symm
    · exact Fin.forall_fin_succ.mpr ⟨⟨rfl,hj⟩,hx⟩
    rwa [used_push])
  have hJ := card_pos.mpr hj
  obtain ⟨ys,A,H,_,_,⟨r,hr⟩,hy,g⟩ := follow C hp hx ht (J.card-1) (by omega)
  have hn' : n+(J.card-1)+1 = (pool c J).card := by omega
  obtain ⟨i,hi,hf⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (pool c J).card by have := H.card; omega)
  obtain ⟨b,hb,_,e⟩ := H.matchable i hf
  have eb : pay h ys b = 1 := by
    simpa [pay,C.home,C.root _ (mem_pool.mp hi)] using e (fun x k ↦ h x k.1)
  have lo (a : Fin (n+(J.card-1)+1) → Slot c) : 1 ≤ pay h ys a := by
    apply le_trans _ (point_le C.pos r)
    rw [hr]
    by_cases z : (a r).1 ∈ J
    · exact (C.root _ z).ge
    exact (C.out _ z).1.le
  refine ⟨_,?_,_,ys,hn',hn'.le.trans (total c J),hy,
    ⟨b,hb,fun a _ ↦ eb.le.trans (lo a)⟩,?_,rfl⟩
  · rcases g with g | ⟨_,_,_,_,e⟩
    · exact g
    rw [e,rate,Nat.cast_sub hJ,Nat.cast_one]
  intro a ha
  have d := (ha.2 b hb).trans_eq eb
  refine ⟨le_antisymm d (lo a),(supported ha.1 hn' ?_).2⟩
  intro s
  by_contra z
  have u := (point_le C.pos s).trans d
  rcases hy s with e | ⟨j,hj,e⟩
  · rw [e] at u
    exact (C.out _ z).1.not_ge u
  rw [e] at u
  exact ((C.out _ z).2.2 _ hj).1.not_ge u

end OnlineTransportation.WFA.Active
