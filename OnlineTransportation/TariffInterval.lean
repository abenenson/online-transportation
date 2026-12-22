module

public import OnlineTransportation.TariffExchange

/-!
# Terminal intervals of eligibility

The proof keeps the unused difference between the comparison charges and
the potential. This also handles a nonempty history at the beginning.
`interval` telescopes over the extension and `whole` starts with the empty prefix.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Priced
open Function Finset

variable {m n : ℕ} {c : Supply m} {X : Type*} {x : Fin n → X}
  {a : Fin n → Slot c} {p : Policy X c} {E : Menu X m}
  {J : Finset (Fin m)}
  {l : ℕ} {z : Fin l → X}

/-- Prefix extension throughout which the indicated sites are eligible. -/
inductive Trail (E : Menu X m) (J : Finset (Fin m)) (z : Fin l → X) :
    {n : ℕ} → (Fin n → X) → Prop
  | refl : Trail E J z z
  | step {n : ℕ} {x : Fin n → X} (y : X) : Trail E J z x → J ⊆ E (push y x) →
      Trail E J z (push y x)

variable (T : Tariff X c)

/-- Sum of actual edge costs plus scaled exact-image work. -/
def D (p : Policy X c) (x : Fin n → X) :=
  base T x (run p x) + T.α * work T x (used (run p x))

theorem fits_support (ha : Injective a) : Fits (support a) a :=
  ⟨ha, fun r ↦ mem_image_of_mem _ (mem_used.mpr ⟨r,rfl⟩)⟩

theorem support_sub : support a ⊆ J ↔ ∀ r, (a r).1 ∈ J := by
  simp [support, used, image_subset_iff]

private theorem charge (y : X) (i : Slot c) (hi : i.1 ∈ J) :
    direct T i.1 y + ∑ j ∈ J, weight T j y i ≤ (T.α + 1) * J.card * edge T y i := by
  have h : (∑ j ∈ J.erase i.1, weight T j y i) ≤
      ∑ _j ∈ J.erase i.1, (T.α + 1) * edge T y i :=
    sum_le_sum fun _ _ ↦ (weights _ _ _ _).2
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi,
    Nat.cast_sub (card_pos.mpr ⟨_,hi⟩), Nat.cast_one] at h
  rw [← sum_erase_add _ _ hi]
  linarith only [h, own T y i]

private theorem accumulate (hp : Rule T E p) (ht : Trail E J z x) (ha : Fits J a) :
    D T p x - D T p z + (∑ j ∈ J, value T j x a) - (∑ j ∈ J, potential T J j x) ≤
      (T.α+1) * J.card * base T x a := by
  induction ht with
  | refl =>
    have h : (∑ j ∈ J, value T j z a) ≤ (T.α+1) * J.card * base T z a := by
      unfold value base
      rw [sum_comm, mul_sum]
      exact sum_le_sum fun r _ ↦ (le_add_of_nonneg_left (direct_pos T _ _)).trans
        (charge T _ _ (ha.2 r))
    rw [sub_self, zero_add]
    exact (sub_le_self _ (sum_nonneg fun j _ ↦ pot_pos T j ha)).trans h
  | @step n x y ht he ih =>
    obtain ⟨i,a,rfl⟩ := Fin.exists_cons a
    obtain ⟨_,hi,h⟩ := fits_push.mp ha
    have old := ih h
    have u := exchange T hp y ha he i.1
    have v := single_le_sum (s := J)
      (f := fun j ↦ potential T J j (push y x) - potential T J j x)
      (fun j _ ↦ sub_nonneg.mpr (pot_mono T j y ha)) hi
    rw [sum_sub_distrib] at v
    have e : D T p (push y x) - D T p x ≤ direct T i.1 y +
        potential T J i.1 (push y x) - potential T J i.1 x := by
      rw [D, D, run_push, base_push, used_push]
      dsimp only at u
      linarith only [u]
    simp only [value_push, sum_add_distrib, base_push]
    linarith only [old,v,e,charge T y i hi]

/-- The comparison need not be optimal or eligible before the interval. -/
theorem interval (hp : Rule T E p) (ha : Injective a) (ht : Trail E (support a) z x) :
    D T p x - D T p z ≤ (T.α+1) * (support a).card * base T x a := by
  have h := accumulate T hp ht (fits_support ha)
  have u := sum_le_sum (s := support a) fun j _ ↦ pot_le T (x := x) j (fits_support ha)
  linarith only [h,u]

theorem D_empty (p : Policy X c) : D T p Fin.elim0 = 0 := by
  obtain ⟨b,_,_,h⟩ := attain_work T Fin.elim0
    (injective_of_subsingleton (run p (n := 0) Fin.elim0))
  rw [D, ← h]
  simp [base]

theorem whole (hp : Rule T all p) (ha : Injective a) :
    D T p x ≤ (T.α+1) * (support a).card * base T x a := by
  have ht {q : ℕ} (x : Fin q → X) (J : Finset (Fin m)) : Trail all J Fin.elim0 x := by
    induction x using Fin.consInduction with
    | elim0 => exact .refl
    | cons y x ih => exact .step y ih (subset_univ _)
  simpa only [D_empty,sub_zero] using interval T hp ha (ht x _)

end OnlineTransportation.WFA.Priced
