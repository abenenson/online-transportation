module

public import OnlineTransportation.Matching

/-!
# Alternating exchange of labelled columns

`switch` grows the path from the new row one old row at a time. It exchanges the two
assignments along that path and conserves the combined cost for any edge weights.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA
open Function Finset

variable {m n : ℕ} {c : Supply m} {M N : Fin n → Slot c} {z : Slot c}

/-- Covering a full-sized target forces an exact bijection. -/
theorem cover {A : Finset (Slot c)} (ha : A.card = n) (h : A ⊆ used M) :
    Injective M ∧ used M = A := by
  have hi : (used M).card ≤ n := card_image_le.trans (card_fin _).le
  have he := eq_of_subset_of_card_le h (hi.trans ha.ge)
  have hj : Set.InjOn M (↑(univ : Finset (Fin n))) := by
    apply card_image_iff.mp
    change (used M).card = _
    rw [← he, ha, card_fin]
  exact ⟨fun i j ↦ hj (mem_univ i) (mem_univ j), he.symm⟩

private theorem grow (hz : z ∉ used N) (hN : Injective N)
    (T : Finset (Fin n)) (k : Slot c) (hk : k ∉ T.image M)
    (he : insert z (T.image N) = insert k (T.image M)) :
    ∃ (S : Finset (Fin n)) (i : Slot c), i ∉ used M ∧
      insert z (S.image N) = insert i (S.image M) := by
  by_cases h : k ∈ used M
  · obtain ⟨r, rfl⟩ := mem_used.mp h
    have hr : r ∉ T := fun hr ↦ hk (mem_image_of_mem _ hr)
    have hf : N r ∉ insert z (T.image N) := by
      intro hn
      rcases mem_insert.mp hn with e | e
      · exact hz (mem_used.mpr ⟨r, e⟩)
      · obtain ⟨s, hs, e⟩ := mem_image.mp e
        exact hr (hN e ▸ hs)
    refine grow hz hN (insert r T) (N r) ?_ ?_
    · rwa [image_insert, ← he]
    · rw [image_insert, image_insert, insert_comm z, he]
  · exact ⟨T, k, h, he⟩
termination_by n - T.card
decreasing_by
  have hlt := card_lt_card (ssubset_insert hr)
  have hub := card_finset_fin_le (insert r T)
  omega

/-- Transfer the new edge and alternate to a free endpoint. The second matching
loses one edge, and the first gains one. All rowwise edge totals are conserved. -/
theorem switch (hM : Injective M) (hz : z ∉ used N) (hN : Injective N)
    (f : Fin n → Slot c → ℝ) :
    ∃ (k : Slot c) (P Q : Fin n → Slot c), k ∉ used M ∧ Injective (push z P) ∧
      used (push z P) = insert k (used M) ∧ Injective Q ∧
      (∑ r, f r (P r)) + (∑ r, f r (Q r)) = (∑ r, f r (M r)) + ∑ r, f r (N r) := by
  obtain ⟨T, k, hk, he⟩ := grow (M := M) hz hN ∅ z (by simp) (by simp)
  let P := fun r ↦ if r ∈ T then N r else M r
  let Q := fun r ↦ if r ∈ T then M r else N r
  have transfer : insert k (T.image M) ⊆ used (push z P) := by
    rw [← he, used_push]
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact (mem_insert_self _ _)
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
    exact mem_insert_of_mem (mem_used.mpr ⟨r, ite_eq_left hr⟩)
  have hall : insert k (used M) ⊆ used (push z P) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact transfer (mem_insert_self _ _)
    obtain ⟨r, rfl⟩ := mem_used.mp hi
    by_cases h : r ∈ T
    · exact transfer (mem_insert_of_mem (mem_image_of_mem _ h))
    rw [used_push]
    exact mem_insert_of_mem (mem_used.mpr ⟨r, ite_eq_right h⟩)
  have cross : ∀ r ∈ T, ∀ s ∉ T, M r ≠ N s := by
    intro r hr s hs e
    have h : N s ∈ insert k (T.image M) :=
      mem_insert_of_mem (mem_image.mpr ⟨r, hr, e⟩)
    rw [← he] at h
    rcases mem_insert.mp h with h | h
    · exact hz (mem_used.mpr ⟨s, h⟩)
    obtain ⟨t, ht, et⟩ := mem_image.mp h
    exact hs (hN et ▸ ht)
  obtain ⟨hp, hu⟩ := cover (by rw [card_insert_of_notMem hk, used_card hM]) hall
  refine ⟨k, P, Q, hk, hp, hu, ?_, ?_⟩
  · intro r s e
    by_cases hr : r ∈ T <;> by_cases hs : s ∈ T <;> simp only [Q, hr, hs, ite_true, ite_false] at e
    · exact hM e
    · exact (cross r hr s hs e).elim
    · exact (cross s hs r hr e.symm).elim
    · exact hN e
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun r _ ↦ by by_cases hr : r ∈ T <;> simp [P, Q, hr, add_comm]

end OnlineTransportation.WFA
