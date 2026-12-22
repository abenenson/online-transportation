module

public import OnlineTransportation.SharpStar

/-!
# Selected-star equality for all nonnegative work weights

`scale_star` keeps the chase inside the prescribed set, including at weight zero.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Active
open Function Finset

variable {m n : ℕ} {c : Supply m} {X : Type*} [PseudoMetricSpace X]
  {J : Finset (Fin m)} {v : Fin m → X} {o : X} {p : Policy X c} {γ : ℝ}
  {x : Fin n → X} {A : Finset (Slot c)}

private theorem compare (hg : 0 ≤ γ) (hp : Minimizes γ v p) (hn : n < c.total)
    (y : X) (i : Slot c) (hi : i ∉ used (run p x)) (L : ℝ)
    (low : ∀ a : Fin (n+1) → Slot c, L ≤ cost v (push y x) a)
    (up : W v (push y x) (insert i (used (run p x))) ≤ L) :
    dist y (v (p n x (run p x) y).1) ≤ dist y (v i.1) := by
  obtain ⟨a,_,_,e⟩ := attain_W v _ (hp.legal (push y x) hn)
  rw [run_push,used_push] at e
  have l := low a
  rw [e] at l
  have u := (hp x hn y).2 i hi
  unfold score at u
  linarith only [u,mul_le_mul_of_nonneg_left (up.trans l) hg]

private theorem stay (hg : 0 ≤ γ) (hp : Minimizes γ v p)
    (C : Chase v o (fun y j ↦ dist y (v j)) J 2)
    {y : X} (hy : y = o ∨ ∃ j ∈ J, y = v j)
    (H : Hole v o (push y x) (used (run p x)))
    (hr : ∃ r, push y x r = o) (hn : n < (pool c J).card) :
    (p n x (run p x) y).1 ∈ J := by
  have hl := hn.trans_le (total c J)
  obtain ⟨i,hi,hf⟩ := exists_mem_notMem_of_card_lt_card
    (show (used (run p x)).card < (pool c J).card by rwa [used_card (hp.legal _ hl.le)])
  have hj := mem_pool.mp hi
  obtain ⟨a,ha,ea,h⟩ := H.matchable i hf
  have u := W_le (x := push y x) (v := v) ha
  rw [ea] at u
  have r : dist o (v i.1) = 1 := C.root _ hj
  have ca : cost v (push y x) a = 1 := by
    simpa [cost,r] using h (fun z k ↦ dist z (v k.1))
  have d := compare hg hp hl y i hf 1 (by
    obtain ⟨t,e⟩ := hr
    intro b
    apply le_trans _ (point_le C.pos t)
    rw [e]
    by_cases g : (b t).1 ∈ J
    · exact (C.root _ g).ge
    exact (C.out _ g).1.le) (u.trans_eq ca)
  by_contra g
  have out := C.out _ g
  rcases hy with rfl|⟨j,hj',rfl⟩
  · exact out.1.not_ge (d.trans_eq r)
  have large := (out.2.2 _ hj').2
  by_cases ne : j = i.1
  · subst j
    rw [dist_self] at d
    exact (out.2.2 _ hj).1.not_ge (by linarith)
  have two : (2:ℝ) ≤ J.card := by exact_mod_cast one_lt_card.mpr ⟨_,hj',_,hj,ne⟩
  change rate J 2 ≤ dist (v j) _ at large
  unfold rate at large
  exact (show (2:ℝ) < dist (v j) (v (p n x (run p x) (v j)).1) by linarith).not_ge
    (d.trans_eq (C.move _ hj' _ hj ne))

private theorem chase_at (hg : 0 ≤ γ) (hp : Minimizes γ v p)
    (C : Chase v o (fun y j ↦ dist y (v j)) J 2)
    (hx : Local v J p x) (ht : Thin J (used (run p x)))
    (t : ℕ) (hn : n+t < (pool c J).card) :
    ∃ (ys : Fin (n+t+1) → X) (B : Finset (Slot c)), Hole v o ys B ∧
      Thin J B ∧ (∃ r, ys r = o) ∧ (∀ r, ys r = o ∨ ∃ j ∈ J, ys r = v j) ∧
      ∃ i ∈ pool c J, i ∉ B ∧ used (run p ys) = insert i B ∧
        cost v ys (run p ys) = 1 + (t:ℝ)*2 := by
  induction t with
  | zero =>
    have hl := hn.trans_le (total c J)
    have H := start o (hp.legal x hl.le) hx
    have g := stay hg hp C (Or.inl rfl) H ⟨0,rfl⟩ hn
    refine ⟨push o x,_,H,ht,⟨0,rfl⟩,?_,_,mem_pool.mpr g,fresh hp.legal hl o,?_,?_⟩
    · rw [Fin.forall_fin_succ]
      exact ⟨Or.inl rfl,fun r ↦ Or.inr ⟨_,(hx r).2,(hx r).1⟩⟩
    · rw [run_push,used_push]
    have eq : cost v x (run p x) = 0 :=
      sum_eq_zero fun r _ ↦ by rw [(hx r).1,dist_self]
    rw [run_push,cost_push,eq]
    simpa using C.root _ g
  | succ t ih =>
    obtain ⟨ys,B,H,hb,⟨r,hr⟩,hy,i,hi,hf,he,hc⟩ := ih (by omega)
    let y := v i.1
    let u := p _ ys (run p ys) y
    have hj := mem_pool.mp hi
    have E : Hole v o (push y ys) (used (run p ys)) := by rw [he]; exact H.extend hf
    have g := stay hg hp C (Or.inr ⟨_,hj,rfl⟩) E ⟨r.succ,hr⟩ hn
    have hu : u ∉ used (run p ys) := fresh hp.legal (hn.trans_le (total c J)) y
    rw [he] at hu
    have ne : i.1 ≠ u.1 := fun e ↦ hu (mem_insert.mpr (Or.inl
      (hb (mem_sdiff.mpr ⟨mem_pool.mpr g,fun h ↦ hu (mem_insert_of_mem h)⟩)
        (mem_sdiff.mpr ⟨hi,hf⟩) e.symm)))
    refine ⟨push y ys,insert i B,H.extend hf,hb.insert i,⟨r.succ,hr⟩,?_,
      u,mem_pool.mpr g,hu,?_,?_⟩
    · rw [Fin.forall_fin_succ]
      exact ⟨Or.inr ⟨_,hj,rfl⟩,hy⟩
    · rw [run_push,used_push,he]; rfl
    rw [run_push,cost_push,hc,Nat.cast_succ]
    change dist y (v u.1) + _ = _
    rw [show dist y (v u.1) = 2 from C.move _ hj _ g ne]
    ring

private theorem attain_star (hg : 0 ≤ γ) (hp : Minimizes γ v p)
    (C : Chase v o (fun y j ↦ dist y (v j)) J 2) (hj : J.Nonempty) :
    Witness v o (fun y j ↦ dist y (v j)) J p (2 * J.card - 1) := by
  let h := fun y j ↦ dist y (v j)
  obtain ⟨n,x,hn,hx,_,ht,_⟩ := preload hp.legal v J (fun _ _ ↦ True) (by
    intro n x hn hx i _ hi _
    have e : cost v x (run p x) = 0 :=
      sum_eq_zero fun r _ ↦ by rw [(hx r).1,dist_self]
    have u := W_le (v := v) (x := push (v i.1) x) (inj_push.mpr ⟨hi,hp.legal x hn.le⟩)
    rw [used_push,cost_push,e,dist_self,add_zero] at u
    have d := compare hg hp hn (v i.1) i hi 0 (fun _ ↦ cost_nonneg) u
    rw [dist_self] at d
    exact ⟨(C.sep _ _ (le_antisymm d dist_nonneg)).symm,trivial⟩)
  have hJ := card_pos.mpr hj
  obtain ⟨ys,A,H,_,⟨r,hr⟩,hy,_,_,_,_,g⟩ := chase_at hg hp C hx ht (J.card-1) (by omega)
  have hn' : n+(J.card-1)+1 = (pool c J).card := by omega
  obtain ⟨i,hi,hf⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (pool c J).card by have := H.card; omega)
  obtain ⟨b,hb,_,e⟩ := H.matchable i hf
  have eb : pay h ys b = 1 := by
    simpa [pay,h,C.root _ (mem_pool.mp hi)] using e (fun x k ↦ h x k.1)
  have lo (a : Fin (n+(J.card-1)+1) → Slot c) : 1 ≤ pay h ys a := by
    apply le_trans _ (point_le C.pos r)
    rw [hr]
    by_cases z : (a r).1 ∈ J
    · exact (C.root _ z).ge
    exact (C.out _ z).1.le
  refine ⟨_,ys,hn',hn'.le.trans (total c J),hy,
    ⟨b,hb,fun a _ ↦ eb.le.trans (lo a)⟩,?_,?_⟩
  case refine_2 =>
    change cost v ys (run p ys) = _
    rw [g,Nat.cast_sub hJ,Nat.cast_one]
    ring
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

open Point

/-- Exact loss on the selected ordinary star for each nonnegative scale. -/
theorem scale_star (c : Supply m) (J : Finset (Fin m)) (hj : J.Nonempty)
    (p : Policy (Radial J) c) (hg : 0 ≤ γ) (hp : Minimizes γ leaf p) :
    Witness leaf hub (fun y j ↦ dist y (leaf j)) J p (2 * J.card - 1) := by
  apply attain_star hg hp _ hj
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact directed_chase J le_rfl

end OnlineTransportation.WFA.Active
