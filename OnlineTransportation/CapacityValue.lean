module

public import OnlineTransportation.FiveLower

/-!
# Three is the minimum number of sites for capacity sensitivity

`five` and `five_free` give both directions of the exact values. The request
coordinates are precisely −4, −1, 0, 1 and 4.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.Game
open Function Finset

open Five

/-- Some pair of positive capacity vectors has different deterministic values
for the same sites and request set containing the sites. -/
def Sensitive (m : ℕ) :=
  0 < m ∧ ∃ (D : Sites m) (U : Set (Request D)) (c d : Supply m) (r s : ℝ),
    (∀ j, D.row j ∈ U) ∧ Value c U r ∧ Value d U s ∧ r ≠ s

/-- At a single center slot the value is three. Every higher center
capacity gives seven halves. -/
theorem five (k : ℕ) (hk : 0 < k) :
    Value (supply k) fivePoints (if k = 1 then 3 else 7/2) := by
  refine ⟨⟨by split <;> norm_num,defend true k,?_⟩,?_⟩
  · simpa [rate] using upper hk true
  rintro _ ⟨_,p,h⟩
  exact Five.lower hk h

/-- The free-set optimum has the same value at all positive center capacities. -/
theorem five_free (k : ℕ) (hk : 0 < k) :
    FreeValue (supply k) fivePoints (13/3) := by
  refine ⟨⟨by norm_num,_,vacancy k,?_⟩,?_⟩
  · simpa [rate] using upper hk false
  rintro _ ⟨_,p,h,g⟩
  exact free_lower hk h g

/-- Three sites suffice, and fewer positive sites cannot witness this effect. -/
theorem minimal : IsLeast {m | Sensitive m} 3 := by
  refine ⟨⟨by decide,D,fivePoints,supply 1,supply 2,3,7/2,homes,?_,?_,by norm_num⟩,?_⟩
  · simpa using five 1 (by decide)
  · simpa using five 2 (by decide)
  rintro m ⟨hm,D,U,c,d,r,s,hu,hr,hs,ne⟩
  by_contra! h
  rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
  · exact ne ((IsLeast.unique hr (one D c U)).trans (IsLeast.unique (one D d U) hs))
  exact ne ((IsLeast.unique hr (two D c U hu)).trans (IsLeast.unique (two D d U hu) hs))

/-- The unit rate cannot be recycled after adding one center slot. -/
theorem not_three (p : Policy D) : ¬ Wins (supply 2) fivePoints p 3 := by
  intro h
  linarith [double_lower h]

/-- The best unrestricted rate with two center slots fails for vacancy-only decisions. -/
theorem not_seven_halves (k : ℕ) (hk : 0 < k) (p : Policy D) (h : Free (supply k) p) :
    ¬ Wins (supply k) fivePoints p (7/2) := by
  intro g
  linarith [free_lower hk h g]

end OnlineTransportation.Game
