module

public import OnlineTransportation.FivePolicy

/-!
# Adaptive lower words for the five-point game

A diversion is followed by a request at the occupied endpoint. The vacancy
lower bound forces the same reply on two different one-request histories.
`lower` and `free_lower` include padding for every positive center supply.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.Game.Five
open Function Finset

variable {k : ℕ} {x y : Request D} {xs : List (Request D)}
  {i j l : Fin 3} {a : List (Fin 3)} {R : ℝ} {p : Policy D}

private theorem chase (hk : 0 < k) (hp : Wins (supply k) fivePoints p R)
    (hs : Allowed fivePoints xs) (hn : xs.length < (supply k).total)
    (e : run p xs = i::a) (hi : i ≠ 0)
    (b : List (Fin 3)) (hl : b.length = xs.length + 1) (hb : (supply k).Fits b) :
    (if a.count 0 = k then 8 else 4) + cost xs (i::a) ≤ R * cost (D.row i::xs) b := by
  have h := hp (D.row i::xs) (allowed_cons.mpr ⟨homes _,hs⟩) hn
  rw [run,e] at h
  let j := p xs (i::a) (D.row i)
  have ne : i ≠ j := by
    have g : (j::i::a).count i ≤ (supply k).cap i := h.1 i
    unfold supply at g
    intro d
    rw [← d,List.count_cons_self,List.count_cons_self] at g
    simp [hi] at g
  have u : (if a.count 0 = k then 8 else 4) ≤ D.d i j := by
    by_cases hj : j = 0
    · have g : (j::i::a).count 0 ≤ (supply k).cap 0 := h.1 0
      rw [hj,List.count_cons_self] at g
      simp [hi,supply] at g
      rw [hj,D.symm,center hi,ite_eq_right (by omega : a.count 0 ≠ k)]
    rw [apart hi hj ne]
    split <;> norm_num
  exact (add_le_add u le_rfl).trans (h.2 b hl hb)

private theorem first (hk : 0 < k) (hp : Wins (supply k) fivePoints p R) (hR : R < 7)
    (hx : x ∈ fivePoints) (h : Interior x) (hy : x.x 0 = 1) :
    p [] [] x = 0 := by
  let i := p [] [] x
  by_contra g
  have hf : (supply k).Fits [i,0] := by
    intro j
    by_cases e : j = 0
    · simp [e,supply,show i ≠ 0 from g]
    simp [supply,List.count_cons,e,Ne.symm e]
    split <;> omega
  have u := chase hk hp (xs := [x]) (a := []) (i := i) (by simp [hx])
    (by simp [Supply.total,Fin.sum_univ_succ,supply]) rfl g _ rfl hf
  simp only [cost,show (D.row i).x i = 0 from D.self _,hy,add_zero,zero_add,mul_one] at u
  split at u <;> linarith [(detail h g).2.2]

private theorem local_first (hp : Wins (supply 1) fivePoints p R) :
    p [] [] (D.row 0) = 0 := by
  have h := (hp [D.row 0] (by simp [homes]) (by rw [total (by decide : 0 < 1)]; simp)).2
    [0] rfl (by unfold Supply.Fits; decide)
  simp only [run,cost,show (D.row 0).x 0 = 0 from D.self _,add_zero,
    mul_zero] at h
  by_contra g
  exact (D.pos _ _ (Ne.symm g)).not_ge h

private theorem endpoint (hp : Wins (supply k) fivePoints p R) (hk : 0 < k)
    (hs : Allowed fivePoints xs) (hn : xs.length < (supply k).total)
    (e : run p xs = a) (h : a.count 0 = k) :
    p xs a (D.row 0) ≠ 0 := by
  have u := (hp (D.row 0 :: xs) (by simp [hs,homes]) hn).1 0
  rw [run,e,cap hk,ite_eq_left rfl] at u
  intro g
  rw [g,List.count_cons_self,h] at u
  omega

private theorem finish (hp : Wins (supply 1) fivePoints p R) (hx : x ∈ fivePoints)
    (he : p [] [] x = 0) (e : p [x] [0] (D.row 0) = i) (hi : i ≠ 0)
    (hl : l ≠ 0) (ne : i ≠ l) :
    12 + x.x 0 ≤ R * x.x l := by
  have hf : (supply 1).Fits [i,0,l] := by
    rcases reflect hi hl ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Supply.Fits <;> decide
  have u := chase (by decide : 0 < 1) hp (xs := [D.row 0,x]) (i := i) (a := [0])
    (by simp [homes,hx]) (by rw [total (by decide : 0 < 1)]; simp)
    (by simp [run,he,e]) hi _ rfl hf
  have d : (D.row 0).x i = 4 := center hi
  simp only [cost,show (D.row i).x i = 0 from D.self _,
    show (D.row 0).x 0 = 0 from D.self _,d,add_zero,zero_add,
    ite_eq_left (by decide : ([0] : List (Fin 3)).count 0 = 1)] at u
  linarith

private theorem predictions (hp : Wins (supply 1) fivePoints p R) :
    p [D.row 0] [0] (D.row 0) ≠ 0 :=
  endpoint hp (by decide) (by simp [homes]) (by rw [total (by decide : 0 < 1)]; simp)
    (by simp [run,local_first hp]) rfl

/-- Two center requests force the loss at unit capacity. -/
theorem unit_lower (hp : Wins (supply 1) fivePoints p R) : 3 ≤ R := by
  obtain h|h := endpoints (predictions hp)
  · have u := finish hp (homes 0) (local_first hp) h (by decide) (l := 2) (by decide)
      (by decide)
    rw [show (D.row 0).x 0 = 0 from D.self _,
      show (D.row 0).x 2 = 4 from center (by decide)] at u
    linarith
  have u := finish hp (homes 0) (local_first hp) h (by decide) (l := 1) (by decide)
    (by decide)
  rw [show (D.row 0).x 0 = 0 from D.self _,
    show (D.row 0).x 1 = 4 from center (by decide)] at u
  linarith

private theorem unit_free (hp : Wins (supply 1) fivePoints p R)
    (hf : Free (supply 1) p) : 13/3 ≤ R := by
  by_contra! h
  have same (x : Request D) (e : p [] [] x = 0) :
      p [x] [0] (D.row 0) = p [D.row 0] [0] (D.row 0) := by
    have u := hf [x] [D.row 0] (by rw [total (by decide : 0 < 1)]; simp)
      (by rw [total (by decide : 0 < 1)]; simp)
    simpa [run,e,local_first hp] using u (by simp [run,e,local_first hp]) (D.row 0)
  obtain g|g := endpoints (predictions hp)
  · have e := first (by decide) hp (by linarith) right (Or.inr (Or.inr rfl))
      (by norm_num [point,arrival,sites,coord,Real.dist_eq])
    have u := finish hp right e ((same _ e).trans g) (by decide) (l := 2)
      (by decide) (by decide)
    norm_num [point,arrival,sites,coord,Real.dist_eq] at u
    linarith
  have e := first (by decide) hp (by linarith) left (Or.inr (Or.inl rfl))
    (by norm_num [point,arrival,sites,coord,Real.dist_eq])
  have u := finish hp left e ((same _ e).trans g) (by decide) (l := 1)
    (by decide) (by decide)
  norm_num [point,arrival,sites,coord,Real.dist_eq] at u
  linarith

/-- Opposite interior requests test both diversions and center exhaustion. -/
theorem double_lower (hp : Wins (supply 2) fivePoints p R) : 7/2 ≤ R := by
  by_contra! h
  have d : (point 1).x 0 = 1 := by norm_num [point,arrival,sites,coord,Real.dist_eq]
  have f : (point (-1)).x 0 = 1 := by norm_num [point,arrival,sites,coord,Real.dist_eq]
  have e := first (by decide) hp (by linarith) right (Or.inr (Or.inr rfl)) d
  let xs := [point (-1),point 1]
  have hx : Allowed fivePoints xs := by simp [xs,left,right]
  have h2 : run p xs = [0,0] := by
    let i := p [point 1] [0] (point (-1))
    have he : run p xs = [i,0] := by simp [xs,i,run,e]
    by_cases hi : i = 0
    · rw [he,hi]
    have hf : (supply 2).Fits [i,0,0] := by
      rcases endpoints hi with e|e <;> rw [e] <;> unfold Supply.Fits <;> decide
    have u := chase (by decide) hp hx (by rw [total (by decide : 0 < 2)]; simp [xs])
      he hi _ rfl hf
    have l := (detail (x := point (-1)) (Or.inr (Or.inl rfl)) hi).2.2
    norm_num [xs,cost,d,f,show (D.row i).x i = 0 from D.self _] at u
    linarith
  let i := p xs [0,0] (D.row 0)
  have hi : i ≠ 0 := endpoint hp (by decide) hx
    (by rw [total (by decide : 0 < 2)]; simp [xs]) h2 rfl
  have he : run p (D.row 0::xs) = [i,0,0] := by rw [run,h2]
  obtain ⟨b,hb,hc,hl⟩ : ∃ b : List (Fin 3), (supply 2).Fits b ∧
      cost (D.row i :: D.row 0 :: xs) b = 4 ∧ b.length = 4 := by
    rcases endpoints hi with g|g <;> rw [g]
    · refine ⟨[1,0,0,2],by unfold Supply.Fits; decide,?_,rfl⟩
      norm_num [xs,cost,row,point,arrival,sites,coord,Real.dist_eq]
    refine ⟨[2,0,1,0],by unfold Supply.Fits; decide,?_,rfl⟩
    norm_num [xs,cost,row,point,arrival,sites,coord,Real.dist_eq]
  have u := chase (by decide) hp (allowed_cons.mpr ⟨homes 0,hx⟩)
    (by rw [total (by decide : 0 < 2)]; simp [xs]) he hi b hl hb
  rw [hc] at u
  norm_num [xs,cost,d,f,show (D.row 0).x i = 4 from center hi] at u
  linarith

private theorem remove {l : ℕ} (hl : 0 < l) (hk : l ≤ k) :
    Removes (supply k) (List.replicate (k-l) 0) (supply l) := by
  intro i
  rw [cap (hl.trans_le hk),cap hl,List.count_replicate]
  simp only [beq_iff_eq]
  split_ifs <;> omega

/-- The restricted game excludes every strictly smaller real factor. -/
theorem lower (hk : 0 < k) (hp : Wins (supply k) fivePoints p R) :
    (if k = 1 then 3 else 7/2 : ℝ) ≤ R := by
  split
  next e => subst k; exact unit_lower hp
  exact double_lower (pad homes hp (remove (by decide : 0 < 2) (by omega)))

/-- Vacancy-only decisions exclude even 7/2, for every central supply. -/
theorem free_lower (hk : 0 < k) (hf : Free (supply k) p)
    (hp : Wins (supply k) fivePoints p R) : 13/3 ≤ R := by
  have h := remove (by decide : 0 < 1) (show 1 ≤ k from hk)
  exact unit_free (pad homes hp h) (pad_free homes hp h hf)

end OnlineTransportation.Game.Five
