module

public import OnlineTransportation.ReplySummary
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fintype.Fin

/-!
# Updating work modulo constants on feasible load vectors

`work_load` removes label dependence. `Sync.step` and `Sync.continue` propagate equality.
`bag_state` and `bag_count` give a finite code at fixed length for a finite alphabet.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Load
open Function Finset

variable {m n q : ℕ} {X : Type*} [PseudoMetricSpace X] {c : Supply m}
  {v : Fin m → X} {x z : Fin n → X} {a b : Fin n → Slot c} {L : ℝ}

private theorem align {k : ℕ} (f g : Fin n → Fin k)
    (h : ∀ j, (List.ofFn f).count j = (List.ofFn g).count j) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, g (e i) = f i := by
  let E := fun j ↦ Fintype.equivOfCardEq
    (α := {i // f i = j}) (β := {i // g i = j})
    (by simpa only [List.count_ofFn,Fintype.card_subtype] using h j)
  exact ⟨Equiv.ofFiberEquiv E,Equiv.ofFiberEquiv_map E⟩

private theorem reindex (a : Fin n → Slot c) (e : Equiv.Perm (Fin n)) :
    used (a ∘ e) = used a := by
  ext k
  rw [mem_used,mem_used,Set.range_comp,e.surjective.range_eq,Set.image_univ]

/-- Load at each label, without copy indices. -/
def load (A : Finset (Slot c)) (j : Fin m) := (A.filter (fun i ↦ i.1 = j)).card

theorem load_count (ha : Injective a) (j : Fin m) :
    load (used a) j = (List.ofFn (fun i ↦ (a i).1)).count j := by
  rw [load,used,filter_image,card_image_of_injective _ ha,List.count_ofFn]

private theorem transport (ha : Injective a) (hb : Injective b)
    (h : load (used a) = load (used b)) :
    W v x (used b) ≤ W v x (used a) := by
  obtain ⟨M,hm,e,u⟩ := attain_W v x ha
  obtain ⟨σ,hs⟩ := align (fun i ↦ (M i).1) (fun i ↦ (b i).1)
    (fun j ↦ by rw [← load_count hm,← load_count hb,e,h])
  have l := W_le (v := v) (x := x) (hb.comp σ.injective)
  rw [reindex] at l
  refine l.trans_eq (Eq.trans ?_ u)
  exact sum_congr rfl fun i _ ↦ by simp only [comp_apply,hs]

/-- The table indexed by labelled images factors through their loads. -/
theorem work_load (ha : Injective a) (hb : Injective b)
    (h : load (used a) = load (used b)) : W v x (used a) = W v x (used b) :=
  le_antisymm (transport hb ha h.symm) (transport ha hb h)

/-- A common offset on all attainable loads of the current size. -/
def Offset (c : Supply m) (v : Fin m → X) (x z : Fin n → X) (L : ℝ) :=
  ∀ a : Fin n → Slot c, Injective a → W v x (used a) = W v z (used a) + L

theorem Offset.flip (h : Offset c v x z L) : Offset c v z x (-L) := by
  intro a ha
  rw [h a ha]; ring

private theorem upper (h : Offset c v x z L) (y : X)
    {a : Fin (n+1) → Slot c} (ha : Injective a) :
    W v (push y x) (used a) ≤ W v (push y z) (used a) + L := by
  obtain ⟨M,hm,e,u⟩ := attain_W v (push y z) ha
  obtain ⟨i,A,rfl⟩ := Fin.exists_cons M
  obtain ⟨hi,hA⟩ := inj_push.mp hm
  obtain ⟨B,hb,d,w⟩ := attain_W v x hA
  have g : Injective (push i B) := inj_push.mpr ⟨by rwa [d],hb⟩
  have l := W_le (v := v) (x := push y x) g
  rw [used_push,d,← used_push,e,cost_push,w,h _ hA] at l
  rw [cost_push] at u
  linarith only [l,u,W_le (v := v) (x := z) hA]

/-- The offset survives each new request, even at a formerly unattainable load. -/
theorem Offset.update (h : Offset c v x z L) (y : X) :
    Offset c v (push y x) (push y z) L := by
  intro a ha
  exact le_antisymm (upper h y ha) (by linarith only [upper h.flip y ha])

variable [NeZero m]

/-- Equality of the two pieces of state used with the fixed policy. -/
def Sync (γ : ℝ) (c : Supply m) (v : Fin m → X) (x z : Fin n → X) (L : ℝ) :=
  used (run (Reply.fixed γ v c) x) = used (run (Reply.fixed γ v c) z) ∧ Offset c v x z L

variable {γ : ℝ}

/-- A policy's reply on the actual run of the supplied history. -/
def answer (p : Policy X c) (x : Fin n → X) (y : X) := p n x (run p x) y

/-- Both the output and the new state are determined by the current state. -/
theorem Sync.step (h : Sync γ c v x z L) (hn : n < c.total) (y : X) :
    let p := Reply.fixed γ v c
    answer p x y = answer p z y ∧ Sync γ c v (push y x) (push y z) L := by
  let p := Reply.fixed γ v c
  have he : used (run p x) = used (run p z) := h.1
  have d (i : Slot c) (hi : i ∉ used (run p x)) :
      score γ v x (used (run p x)) y i = score γ v z (used (run p x)) y i + γ*L := by
    have ha : Injective (run p x) := Minimizes.legal (Reply.minimizes γ v c) x hn.le
    have a := h.2.update y _ (inj_push.mpr ⟨hi,ha⟩)
    rw [used_push] at a
    rw [score,score,a]
    ring
  have eq : p n x (run p x) y = p n z (run p z) y := by
    apply congrArg (Reply.tie c)
    rw [← he]
    funext i
    apply propext
    apply and_congr_right
    intro hi
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [d i hi,d j hj,add_le_add_iff_right]
  refine ⟨eq,?_,h.2.update y⟩
  change used (run p _) = used (run p _)
  rw [run_push,run_push,used_push,used_push,eq,he]

/-- Decisions in chronological order on a continuation. -/
def answers (p : Policy X c) : {n : ℕ} → (Fin n → X) → List X → List (Slot c)
  | _, _, [] => []
  | _, x, y :: ys => answer p x y :: answers p (push y x) ys

/-- All future labels agree up to any feasible horizon. -/
theorem Sync.continue (h : Sync γ c v x z L) (ys : List X) (hn : n + ys.length ≤ c.total) :
    answers (Reply.fixed γ v c) x ys = answers (Reply.fixed γ v c) z ys := by
  induction ys generalizing n with
  | nil => rfl
  | cons y ys ih =>
    rw [List.length_cons] at hn
    obtain ⟨d,g⟩ := h.step (by omega) y
    rw [answers,answers,d,ih g (by omega)]

/-- Multiset code of a word in a finite alphabet. -/
def bag (f : Fin n → Fin q) : Sym (Fin q) n :=
  ⟨List.ofFn f,by simp⟩

theorem bag_count (q n : ℕ) :
    Fintype.card (Sym (Fin q) n) = (q+n-1).choose n := by
  rw [Sym.card_sym_eq_choose,Fintype.card_fin]

omit [NeZero m] in
private theorem permute (e : Equiv.Perm (Fin n)) (h : z ∘ e = x) (ha : Injective a) :
    W v x (used a) ≤ W v z (used a) := by
  obtain ⟨M,hm,u,d⟩ := attain_W v z ha
  have l := W_le (x := x) (v := v) (hm.comp e.injective)
  rw [reindex,u] at l
  refine l.trans_eq (Eq.trans ?_ d)
  rw [← h]
  exact Equiv.sum_comp e (fun i ↦ dist (z i) (v (M i).1))

omit [NeZero m] in
/-- A multiset determines the whole load table, before quotienting by constants. -/
theorem bag_state (c : Supply m) (v : Fin m → X) (T : Fin q → X) {f g : Fin n → Fin q}
    (h : bag f = bag g) : Offset c v (T ∘ f) (T ∘ g) 0 := by
  have eq : (List.ofFn f : Multiset (Fin q)) = List.ofFn g := congrArg Subtype.val h
  obtain ⟨e,he⟩ := align f g (fun j ↦ by
    simpa using congrArg (Multiset.count j) eq)
  have eg : (T ∘ g) ∘ e = T ∘ f := funext fun i ↦ congrArg T (he i)
  have ef : (T ∘ f) ∘ e.symm = T ∘ g := by rw [← eg]; ext; simp
  intro a ha
  rw [add_zero]
  exact le_antisymm (permute e eg ha) (permute e.symm ef ha)

/-- Increment the multiset directly, retaining no row order. -/
theorem bag_update (f : Fin n → Fin q) (i : Fin q) :
    bag (push i f) = Sym.cons i (bag f) := by
  apply Subtype.ext
  simp [bag,push,List.ofFn_succ,Sym.cons]

end OnlineTransportation.WFA.Load
