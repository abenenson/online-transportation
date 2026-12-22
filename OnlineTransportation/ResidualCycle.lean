module

public import OnlineTransportation.ResidualWalk

/-!
# Cycle elimination for residual walks

`shorten` preserves both endpoints while removing repeated sites, including those
represented by distinct labels. It proves `no_negative_cycle` for arbitrary walks.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Residual
open Function

variable {m n : ℕ} {X : Type*} [PseudoMetricSpace X] {c : Supply m}
  {v : Fin m → X} {x : Fin n → X} {M : Fin n → Slot c}

/-- The terminal site and every source site are different. -/
def Simple (M : Fin n → Slot c) (L : List (Fin n)) (w : Fin m) :=
  (w :: L.map (src M)).Nodup

theorem Simple.length {L : List (Fin n)} {w : Fin m} (h : Simple M L w) :
    L.length ≤ m - 1 := by
  have he := List.Nodup.length_le_card h
  simp only [List.length_cons, List.length_map, Fintype.card_fin] at he
  omega

theorem Simple.rows {L : List (Fin n)} {w : Fin m} (h : Simple M L w) : L.Nodup :=
  List.Nodup.of_map _ (List.nodup_cons.mp h).2

private theorem cut (hM : Injective M) (ho : cost v x M = W v x (used M))
    (L : List (Fin n)) (w : Fin m) (h : (L.map (src M)).Nodup)
    (hw : w ∈ L.map (src M)) :
    ∃ P, Simple M P w ∧ start M P w = start M L w ∧
      walk v x M P w ≤ walk v x M L w ∧ P.length < L.length := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hr
  have hL := List.Nodup.of_map _ h
  rw [List.map_append] at h
  have hb := (List.nodup_append.mp h).2.1
  rw [show A ++ r :: B = (A ++ [r]) ++ B by simp] at hL ⊢
  have hn := cycle hM ho A r (List.nodup_append.mp hL).1
  have he : start M (A ++ [r]) (src M r) = src M r := by rw [start_append]; rfl
  refine ⟨B, hb, ?_, ?_, ?_⟩
  · rw [start_append, he]
  · rw [walk_append, he]
    exact le_add_of_nonneg_right hn
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- Shorten an arbitrary walk without increasing its signed length. Equal hop count
means the input was already simple. -/
theorem shorten (hM : Injective M) (ho : cost v x M = W v x (used M))
    (L : List (Fin n)) (w : Fin m) :
    ∃ P, Simple M P w ∧ start M P w = start M L w ∧ walk v x M P w ≤ walk v x M L w ∧
      (P = L ∨ P.length < L.length) := by
  induction L generalizing w with
  | nil => exact ⟨[], by simp [Simple], rfl, le_rfl, Or.inl rfl⟩
  | cons r L ih =>
    obtain ⟨P, hs, he, hc, hl⟩ := ih (src M r)
    have hd : ((r :: P).map (src M)).Nodup := hs
    have hw : walk v x M (r :: P) w ≤ walk v x M (r :: L) w :=
      add_le_add_left hc _
    have ht : start M (r :: P) w = start M (r :: L) w := he
    by_cases h : w ∈ (r :: P).map (src M)
    · obtain ⟨Q, hq, hstart, hcost, hlen⟩ := cut hM ho _ _ hd h
      refine ⟨Q, hq, hstart.trans ht, hcost.trans hw, Or.inr ?_⟩
      rcases hl with rfl | hl
      · exact hlen
      exact hlen.trans (by simpa using hl)
    refine ⟨r :: P, List.nodup_cons.mpr ⟨h, hd⟩, ht, hw, ?_⟩
    rcases hl with rfl | hl
    · exact Or.inl rfl
    exact Or.inr (by simpa using hl)

private theorem start_mem (M : Fin n → Slot c) (r : Fin n) (L : List (Fin n)) (w : Fin m) :
    start M (r :: L) w ∈ (r :: L).map (src M) := by
  induction L generalizing r w with
  | nil => exact List.mem_cons_self
  | cons s L ih => exact List.mem_cons_of_mem _ (ih s (src M r))

/-- No nonnegativity assumption on individual edges, and no simplicity assumption. -/
theorem no_negative_cycle (hM : Injective M) (ho : cost v x M = W v x (used M))
    (L : List (Fin n)) (w : Fin m) (hc : start M L w = w) :
    0 ≤ walk v x M L w := by
  obtain ⟨P, hs, he, hw, _⟩ := shorten hM ho L w
  cases P with
  | nil => exact hw
  | cons r P =>
    have h := start_mem M r P w
    rw [he, hc] at h
    exact ((List.nodup_cons.mp hs).1 h).elim

end OnlineTransportation.WFA.Residual
