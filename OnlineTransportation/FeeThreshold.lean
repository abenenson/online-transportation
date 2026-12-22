module

public import OnlineTransportation.Directed

/-!
# Threshold matching opens every site at singleton optimum support

`all_open` computes the two bills. `near_count` lets the ratio approach the site count.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Threshold
open Function Finset

open Priced
variable {m n : ℕ} [NeZero m] {δ : ℝ}

/-- There is room for the full word at each site. -/
def stock (m : ℕ) [NeZero m] : Supply m := ⟨fun _ ↦ m,fun _ ↦ Nat.pos_of_ne_zero (NeZero.ne _)⟩

/-- Unit opening charges. -/
def fees (m : ℕ) : Fees m := ⟨fun _ ↦ 1,fun _ ↦ zero_le_one⟩

/-- Equidistant points at positive separation. -/
def uniform (m : ℕ) (hd : 0 < δ) : Directed (Fin m) 1 where
  cost x y := if x = y then 0 else δ
  one := le_rfl
  pos _ _ := by split <;> positivity
  self _ := by simp
  sep _ _ h := by simpa [h]
  tri x y z := by split_ifs <;> first | positivity | linarith | grind
  rev x y := by simp [eq_comm]

/-- No marginal prices. -/
def table (m : ℕ) [NeZero m] (hd : 0 < δ) :=
  arcs (uniform m hd) id (freeCopies (stock m))

variable (hd : 0 < δ) {p : Policy (Fin m) (stock m)}

private theorem level (x : Fin (n+1) → Fin m) (hn : n < (stock m).total) :
    1 ≤ L (table m hd) (fees m) x := by
  obtain ⟨a,_,e⟩ := min_L (table m hd) (fees m) x hn
  rw [← e]
  have h : (a 0).1 ∈ support a := mem_image_of_mem _ (mem_used.mpr ⟨0,rfl⟩)
  exact (peak_ge (fees m) h).trans (le_add_of_nonneg_left (base_pos _))

private theorem zero {x : Fin n → Fin m} {a : Fin n → Slot (stock m)}
    (h : ∀ r, (a r).1 = x r) : base (table m hd) x a = 0 := by
  simp [base,edge,table,arcs,freeCopies,uniform,h]

/-- Distinct requests at home force local decisions even with ties among copies. -/
theorem local_run (hp : Priced.Rule (table m hd) (eligible (table m hd) (fees m)) p)
    (x : Fin n → Fin m) (hn : n ≤ (stock m).total) (hx : Injective x) :
    ∀ r, (run p x r).1 = x r := by
  induction x using Fin.consInduction with
  | elim0 => exact fun r ↦ r.elim0
  | @cons n y x ih =>
    have hy := Fin.cons_injective_iff.mp hx
    have old := ih (Nat.le_of_succ_le hn) hy.2
    rw [show Fin.cons y x = push y x from rfl,run_push]
    refine Fin.forall_fin_succ.mpr ⟨?_,old⟩
    let i : Slot (stock m) := ⟨y,⟨0,(stock m).pos y⟩⟩
    let j := p n x (run p x) y
    let T := table m hd
    have hi : i ∉ used (run p x) := by
      intro h
      obtain ⟨r,e⟩ := mem_used.mp h
      exact hy.1 ⟨r,(old r).symm.trans (congrArg Sigma.fst e)⟩
    have ha := inj_push.mpr ⟨hi,hp.legal x (Nat.le_of_succ_le hn)⟩
    have hb := hp.legal (push y x) hn
    rw [run_push] at hb
    obtain ⟨a,_,_,e⟩ := attain_work T (push y x) hb
    have b := (base_pos T).trans_eq e
    have u := work_le T (x := push y x) ha
    rw [used_push,zero hd (Fin.forall_fin_succ.mpr ⟨rfl,old⟩)] at u
    rw [used_push] at b
    have l := (hp x hn y).2.2 i hi ((admitted _ _).mpr (level hd (push y x) hn))
    change j.1 = y
    by_contra ne
    change bid T x _ y j ≤ bid T x _ y i at l
    have aj : edge T y j = δ := by simp [edge,T,table,arcs,uniform,freeCopies,Ne.symm ne]
    have ai : edge T y i = 0 := by simp [edge,T,table,arcs,uniform,freeCopies,i]
    rw [bid,bid,aj,ai,show T.α = 1 from rfl] at l
    change 0 ≤ work T (push y x) (insert j (used (run p x))) at b
    linarith only [hd,l,b,u]

/-- The local injection realizes the threshold at every nonempty distinct prefix. -/
theorem unit_level (x : Fin (n+1) → Fin m) (hx : Injective x) :
    L (table m hd) (fees m) x = 1 := by
  let a : Fin (n+1) → Slot (stock m) := fun r ↦ ⟨x r,⟨0,(stock m).pos _⟩⟩
  have ha : Injective a := fun _ _ e ↦ hx (congrArg Sigma.fst e)
  apply le_antisymm _ (level hd x (room ha))
  apply (L_le _ _ ha).trans
  rw [zero hd (x := x) (a := a) (fun _ ↦ rfl),zero_add]
  exact peak_le _ zero_le_one fun _ _ ↦ le_rfl

private theorem formula (a : Fin m → Slot (stock m)) :
    totalBill (table m hd) (fees m) id a =
      (∑ r, if r = (a r).1 then 0 else δ) + (support a).card := by
  rw [totalBill,free_bill _ (fun _ ↦ rfl)]
  simp [table,arcs,uniform,paid,fees]

private theorem single (a : Fin m → Slot (stock m)) (h : (support a).card = 1) :
    totalBill (table m hd) (fees m) id a = 1 + ((m:ℝ)-1)*δ := by
  obtain ⟨j,hj⟩ := card_eq_one.mp h
  have e (r) : (a r).1 = j := mem_singleton.mp (hj ▸
    (show (a r).1 ∈ support a from mem_image_of_mem _ (mem_used.mpr ⟨r,rfl⟩)))
  rw [formula,h]
  have q (r : Fin m) : (if r = j then 0 else δ) = δ - if r = j then δ else 0 := by
    split <;> simp
  simp_rw [e,q]
  simp [sum_sub_distrib]
  ring

/-- For arbitrarily small separation the threshold rule pays m against a bill
approaching one. Every optimal comparator opens just one site. -/
theorem all_open (small : ((m:ℝ)-1)*δ < 1)
    (hp : Priced.Rule (table m hd) (eligible (table m hd) (fees m)) p) :
    let F := totalBill (table m hd) (fees m) (id : Fin m → Fin m)
    m ≤ (stock m).total ∧ (support (run p id)).card = m ∧ F (run p id) = m ∧
      (∃ a, Injective a ∧ ∀ b, Injective b → F a ≤ F b) ∧
      ∀ a, Injective a → (∀ b, Injective b → F a ≤ F b) →
        (support a).card = 1 ∧ F a = 1 + ((m:ℝ)-1)*δ := by
  intro F
  let b : Fin m → Slot (stock m) := fun i ↦ ⟨0,i⟩
  have hb : Injective b := fun _ _ e ↦ Fin.ext (congrArg (fun j : Slot (stock m) ↦ j.2.val) e)
  have hn := room hb
  have s := local_run hd hp id hn injective_id
  have q : (support (run p id)).card = m := by
    simp [support,used,image_image,Function.comp_def,s]
  refine ⟨hn,q,?_,total_optimal _ _ _ hn,fun a _ h ↦ ?_⟩
  · unfold F
    simp [formula,s,q]
  have u := h b hb
  have w : (support b).card = 1 := by
    simp [b,support,used,image_image,Function.comp_def,image_const]
  unfold F at u
  rw [single hd b w,formula] at u
  have z : (0:ℝ) ≤ ∑ r, if r = (a r).1 then 0 else δ :=
    sum_nonneg fun _ _ ↦ by split <;> positivity
  have l : 0 < (support a).card :=
    card_pos.mpr ⟨_,mem_image_of_mem _ (mem_used.mpr ⟨0,rfl⟩)⟩
  have t : (support a).card < 2 := by
    exact_mod_cast (show ((support a).card : ℝ) < 2 by linarith)
  have e : (support a).card = 1 := by omega
  exact ⟨e,single hd _ e⟩

/-- The spacing meets both strict bounds and defeats every choice of ties. -/
structure Counterexample (m : ℕ) [NeZero m] (R : ℝ) (hd : 0 < δ) : Prop where
  small : ((m:ℝ)-1)*δ < 1
  defeat : ∀ p : Policy (Fin m) (stock m),
    Priced.Rule (table m hd) (eligible (table m hd) (fees m)) p →
    let F := totalBill (table m hd) (fees m) (id : Fin m → Fin m)
    (∃ a, Injective a ∧ ∀ b, Injective b → F a ≤ F b) ∧
    ∀ a, Injective a → (∀ b, Injective b → F a ≤ F b) →
      (support a).card = 1 ∧ R * F a < F (run p id)

/-- Each nonnegative target strictly below m fails already at singleton support. -/
theorem near_count (m : ℕ) [NeZero m] (R : ℝ) (hr : 0 ≤ R) (lt : R < m) :
    ∃ (δ : ℝ) (hd : 0 < δ), Counterexample m R hd := by
  have pm : 0 < (m:ℝ) := hr.trans_lt lt
  let d := ((m:ℝ)-R) / ((R+1)*m*m)
  have h : 0 < d := div_pos (sub_pos.mpr lt) (by positivity)
  have e : (R+1)*m*m*d = m-R := mul_div_cancel₀ _ (by positivity)
  have u : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have t : ((m:ℝ)-1)*d < 1 := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ m by positivity)
    have l : (m:ℝ)*d ≤ 1 := by
      apply le_of_mul_le_mul_left _ (show 0 < (R+1)*m by positivity)
      linarith only [e,hr,mul_nonneg hr (sub_nonneg.mpr u)]
    nlinarith
  refine ⟨d,h,t,fun p hp ↦ ?_⟩
  obtain ⟨_,_,w,e₀,o⟩ := all_open h t hp
  refine ⟨e₀,fun a ha q ↦ ?_⟩
  obtain ⟨s,b⟩ := o a ha q
  refine ⟨s,?_⟩
  rw [w,b]
  have d1 : R*m*d ≤ R*m*m*d := by
    linarith only [mul_nonneg (sub_nonneg.mpr u) (mul_nonneg (mul_nonneg hr pm.le) h.le)]
  linarith only [e,d1,mul_nonneg hr h.le,mul_pos (mul_pos pm pm) h]

end OnlineTransportation.WFA.Threshold
