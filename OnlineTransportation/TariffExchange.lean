module

public import OnlineTransportation.Tariff

/-!
# Exchange restricted to a comparison pool

A column penalty forces the endpoint and every column transferred to the
smaller comparison to stay inside the pool. It cancels on the old image.
`exchange` compares one actual bid with the increase of a restricted potential.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Priced
open Function Finset

variable {m n : ℕ} {c : Supply m} {X : Type*} {x : Fin n → X}
  {a : Fin n → Slot c} {p : Policy X c} {E : Menu X m}
  {J : Finset (Fin m)}

/-- Comparison feasible using only J. -/
def Fits (J : Finset (Fin m)) (a : Fin n → Slot c) :=
  Injective a ∧ ∀ r, (a r).1 ∈ J

variable (T : Tariff X c)

/-- Shifted weight of a labelled edge. -/
def weight (j : Fin m) (y : X) (i : Slot c) :=
  T.α * edge T y i + (gap T j i.1 + T.w i) - shift T j y

/-- Direct component not charged to potential increments. -/
def direct (j : Fin m) (y : X) := T.h y j + shift T j y

/-- Sum of shifted weights. -/
def value (j : Fin m) (x : Fin n → X) (a : Fin n → Slot c) :=
  ∑ r, weight T j (x r) (a r)

/-- Potential on a fixed comparison pool. -/
def potential (J : Finset (Fin m)) (j : Fin m) (x : Fin n → X) :=
  sInf (value T j x '' {a | Fits J a})

theorem weights (j : Fin m) (y : X) (i : Slot c) :
    0 ≤ weight T j y i ∧ weight T j y i ≤ (T.α + 1) * edge T y i := by
  obtain ⟨h,g⟩ := shifts T y j i.1
  unfold weight edge
  constructor
  · linarith only [h, T.nonneg i, mul_nonneg (alpha_pos T) (T.nonneg i)]
  · linarith only [g]

theorem direct_pos (j : Fin m) (y : X) : 0 ≤ direct T j y := by
  have h := (shifts T y j j).2
  rw [diagonal T y j] at h
  unfold direct
  linarith

theorem own (y : X) (i : Slot c) :
    direct T i.1 y + weight T i.1 y i = (T.α + 1) * edge T y i := by
  rw [direct, weight, diagonal T y, edge]
  ring

theorem value_push (j : Fin m) (y : X) (i : Slot c) :
    value T j (push y x) (push i a) = weight T j y i + value T j x a := by
  simp [value, push, Fin.sum_univ_succ]

theorem value_eq (j : Fin m) (ha : Injective a) :
    value T j x a = T.α * base T x a + (∑ k ∈ used a, (gap T j k.1 + T.w k)) -
      ∑ r, shift T j (x r) := by
  rw [base, used, sum_image ha.injOn, mul_sum]
  simp only [value, weight, sum_sub_distrib, sum_add_distrib]

theorem fits_push {i : Slot c} :
    Fits J (push i a) ↔ i ∉ used a ∧ i.1 ∈ J ∧ Fits J a := by
  simp only [Fits, inj_push, Fin.forall_fin_succ, push, Fin.cons_zero, Fin.cons_succ]
  tauto

theorem pot_le (j : Fin m) (ha : Fits J a) : potential T J j x ≤ value T j x a := by
  obtain ⟨_,_,e,h⟩ := attain (value T j x) (s := {b | Fits J b}) ⟨a,ha⟩
  exact e.ge.trans (h a ha)

theorem pot_attain (j : Fin m) (x : Fin n → X) (ha : Fits J a) :
    ∃ b : Fin n → Slot c, Fits J b ∧ value T j x b = potential T J j x := by
  obtain ⟨b,h,e,_⟩ := attain (value T j x) (s := {b | Fits J b}) ⟨a,ha⟩
  exact ⟨b,h,e⟩

theorem pot_pos (j : Fin m) (ha : Fits J a) : 0 ≤ potential T J j x := by
  obtain ⟨b,_,e⟩ := pot_attain T j x ha
  rw [← e]
  exact sum_nonneg fun _ _ ↦ (weights _ _ _ _).1

theorem pot_mono (j : Fin m) (y : X) {i : Slot c} (ha : Fits J (push i a)) :
    potential T J j x ≤ potential T J j (push y x) := by
  obtain ⟨b,h,e⟩ := pot_attain T j (push y x) ha
  obtain ⟨u,b,rfl⟩ := Fin.exists_cons b
  rw [← e, value_push]
  exact (pot_le T j (fits_push.mp h).2.2).trans
    (le_add_of_nonneg_left (weights _ _ _ _).1)

private theorem restricted {M N : Fin n → Slot c} {z : Slot c}
    (hM : Injective M) (hN : Fits J (push z N)) (f : Fin n → Slot c → ℝ)
    (hf : ∀ r i, 0 ≤ f r i) :
    ∃ (k : Slot c) (P Q : Fin n → Slot c), k ∉ used M ∧ k.1 ∈ J ∧
      Injective (push z P) ∧ used (push z P) = insert k (used M) ∧ Fits J Q ∧
      (∑ r, f r (P r)) + (∑ r, f r (Q r)) = (∑ r, f r (M r)) + ∑ r, f r (N r) := by
  obtain ⟨hz,hj,hn,h⟩ := fits_push.mp hN
  let L := (∑ r, f r (M r)) + ∑ r, f r (N r)
  have hL : 0 ≤ L :=
    add_nonneg (sum_nonneg fun _ _ ↦ hf _ _) (sum_nonneg fun _ _ ↦ hf _ _)
  let g := fun i : Slot c ↦ if i.1 ∈ J then (0 : ℝ) else L + 1
  have hg (i) : 0 ≤ g i := by unfold g; split <;> linarith
  obtain ⟨k,P,Q,hk,hp,hu,hq,e⟩ := switch hM hz hn (fun r i ↦ f r i + g i)
  simp only [sum_add_distrib] at e
  have eq : (∑ r, g (P r)) = g k + ∑ r, g (M r) := by
    have d := congrArg (fun s ↦ ∑ i ∈ s, g i) hu
    rw [sum_insert hk, used, used, sum_image hp.injOn, sum_image hM.injOn,
      Fin.sum_univ_succ] at d
    simpa [push,g,hj] using d
  have en : (∑ r, g (N r)) = 0 := sum_eq_zero fun r _ ↦ ite_eq_left (h r)
  rw [eq, en] at e
  have u : g k + (∑ r, g (Q r)) ≤ L := by
    unfold L
    linarith only [e, sum_nonneg (s := univ) fun r _ ↦ hf r (P r),
      sum_nonneg (s := univ) fun r _ ↦ hf r (Q r)]
  have sk : k.1 ∈ J := by
    by_contra he
    rw [show g k = L+1 from ite_eq_right he] at u
    linarith [sum_nonneg (s := univ) fun r _ ↦ hg (Q r)]
  have sq (r) : (Q r).1 ∈ J := by
    by_contra he
    have l := single_le_sum (s := univ) (f := fun t ↦ g (Q t))
      (fun _ _ ↦ hg _) (mem_univ r)
    rw [show g (Q r) = L+1 from ite_eq_right he] at l
    linarith [hg k]
  refine ⟨k,P,Q,hk,sk,hp,hu,⟨hq,sq⟩,?_⟩
  rw [show g k = 0 from ite_eq_left sk,
    show (∑ r, g (Q r)) = 0 from sum_eq_zero fun r _ ↦ ite_eq_left (sq r)] at e
  linarith only [e]

/-- One step of scaled matching against any eligible comparison pool. -/
theorem exchange (hp : Rule T E p) (y : X) {i : Slot c} (ha : Fits J (push i a))
    (he : J ⊆ E (push y x)) (j : Fin m) :
    let A := used (run p x)
    let u := p n x (run p x) y
    edge T y u + T.α * (work T (push y x) (insert u A) - work T x A) ≤
      direct T j y + potential T J j (push y x) - potential T J j x := by
  have hn : n < c.total := room ha.1
  obtain ⟨M,hM,hm,cm⟩ := attain_work T x (hp.legal x hn.le)
  obtain ⟨N,hN,cn⟩ := pot_attain T j (push y x) ha
  obtain ⟨z,B,rfl⟩ := Fin.exists_cons N
  obtain ⟨k,P,Q,hk,hj,hP,hu,hq,hs⟩ := restricted hM hN
    (fun r ↦ weight T j (x r)) (fun _ _ ↦ (weights _ _ _ _).1)
  rw [hm] at hk hu
  have bal : value T j (push y x) (push z P) + value T j x Q =
      value T j x M + potential T J j (push y x) := by
    rw [← cn, value_push, value_push]
    unfold value
    linarith only [hs]
  rw [value_eq T j hP, value_eq T j hM, hu, hm, sum_insert hk, Fin.sum_univ_succ, cm] at bal
  simp only [push, Fin.cons_zero, Fin.cons_succ] at bal
  have hw := work_le T (x := push y x) hP
  rw [hu] at hw
  have hmin := (hp x hn y).2.2 k hk (he hj)
  have alt : edge T y k ≤ direct T j y + gap T j k.1 + T.w k - shift T j y := by
    unfold edge direct
    linarith only [gap_ge T y j k.1]
  unfold bid at hmin
  dsimp only
  linarith only [bal, pot_le T (x := x) j hq,
    mul_le_mul_of_nonneg_left hw (alpha_pos T), hmin, alt]

end OnlineTransportation.WFA.Priced
