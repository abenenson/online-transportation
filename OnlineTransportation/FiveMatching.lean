module

public import OnlineTransportation.LoadState
public import OnlineTransportation.CapacityValue

/-!
# Matching WFA on the five-point game

`five_lower` reconstructs slot histories from admissible rows. `five_upper` uses prices
while the center is available and a comparison of the two work values when it fills.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.Game.Five.Slots
open Function Finset

open scoped Classical

variable {n k : ℕ} {c : Supply 3} {a b : List (Fin 3)} {x y : Request D}
  {xs : List (Request D)} {i j l : Fin 3} {p : WFA.Policy ℝ c} {R : ℝ}

/-- Exact coordinates allowed in the slot game. -/
def coords : Set ℝ := {-4,-1,0,1,4}

/-- The original prefix guarantee with labelled copies. -/
def WinsAt (c : Supply 3) (p : WFA.Policy ℝ c) (R : ℝ) :=
  WFA.Legal p ∧ ∀ n (z : Fin n → ℝ), (∀ r, z r ∈ coords) →
    ∀ A : Fin n → WFA.Slot c, Injective A →
      WFA.cost coord z (WFA.run p z) ≤ R * WFA.cost coord z A

private abbrev proj (A : Fin n → WFA.Slot c) := List.ofFn (fun r ↦ (A r).1)
private abbrev profiles (z : Fin n → ℝ) := List.ofFn (point ∘ z)

private theorem cons {α β : Type*} (f : α → β) (x : α) (z : Fin n → α) :
    List.ofFn (f ∘ WFA.push x z) = f x :: List.ofFn (f ∘ z) := by
  simp [List.ofFn_succ,WFA.push,Function.comp_def]

private theorem proj_push (i : WFA.Slot c) (A : Fin n → WFA.Slot c) :
    proj (WFA.push i A) = i.1 :: proj A := cons Sigma.fst _ _

private theorem project (z : Fin n → ℝ) (A : Fin n → WFA.Slot c) :
    cost (profiles z) (proj A) = WFA.cost coord z A := by
  induction z using Fin.consInduction with
  | elim0 => simp [profiles,proj,cost,WFA.empty_cost]
  | cons y z ih =>
    obtain ⟨i,A,rfl⟩ := Fin.exists_cons A
    rw [WFA.cost_push,proj_push,profiles,cons,cost]
    exact congrArg (_ + ·) (ih A)

private theorem counts_eq {A : Fin n → WFA.Slot c} (ha : Injective A) (j : Fin 3) :
    ((WFA.used A).filter (fun i ↦ i.1 = j)).card = (proj A).count j :=
  WFA.Load.load_count ha j

private theorem fiber (c : Supply 3) (j : Fin 3) :
    (univ.filter (fun i : WFA.Slot c ↦ i.1 = j)).card = c.cap j := by
  have e : univ.filter (fun i : WFA.Slot c ↦ i.1 = j) =
      univ.image (fun i : Fin (c.cap j) ↦ (⟨j,i⟩ : WFA.Slot c)) := by
    ext ⟨u,r⟩
    by_cases h : u = j
    · subst u; simp
    simp [h,Ne.symm h]
  rw [e,card_image_of_injective _ (by intro a b e; simpa using e),card_fin]

private theorem fits {A : Fin n → WFA.Slot c} (ha : Injective A) : c.Fits (proj A) := by
  intro j
  rw [← counts_eq ha,← fiber c j]
  exact card_le_card fun i h ↦ mem_filter.mpr ⟨mem_univ i,(mem_filter.mp h).2⟩

private theorem free {A : Fin n → WFA.Slot c} (ha : Injective A)
    (h : j ∈ c.free (proj A)) : ∃ i ∉ WFA.used A, i.1 = j := by
  rw [Supply.mem_free,← counts_eq ha,← fiber c j] at h
  obtain ⟨i,hi,ne⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨i,fun g ↦ ne (mem_filter.mpr ⟨g,(mem_filter.mp hi).2⟩),(mem_filter.mp hi).2⟩

private theorem lift (h : c.Fits a) (e : a.length = n) :
    ∃ A : Fin n → WFA.Slot c, Injective A ∧ proj A = a := by
  induction a generalizing n with
  | nil =>
    subst n
    exact ⟨Fin.elim0,fun i ↦ Fin.elim0 i,by simp [proj]⟩
  | cons i a ih =>
    subst n
    obtain ⟨A,ha,eq⟩ := ih (fun j ↦ by
      have d := h j
      rw [List.count_cons] at d
      omega) rfl
    have g := h i
    rw [List.count_cons_self,← eq] at g
    obtain ⟨s,hs,es⟩ := free ha (Supply.mem_free.mpr g)
    exact ⟨WFA.push s A,WFA.inj_push.mpr ⟨hs,ha⟩,by rw [proj_push,eq,es]⟩

private def read (x : Request D) := (x.x 1 - x.x 2) / 2

private theorem inverse {t : ℝ} (ht : t ∈ coords) : read (point t) = t := by
  simp only [coords,Set.mem_insert_iff,Set.mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl <;> norm_num [read,point,arrival,sites,coord,Real.dist_eq]

private abbrev word (xs : List (Request D)) := read ∘ xs.get

private theorem word_cons (y : Request D) (xs : List (Request D)) :
    word (y::xs) = WFA.push (read y) (word xs) := by
  funext r
  cases r using Fin.cases <;> simp [word,WFA.push]

private theorem correct (h : Allowed fivePoints xs) :
    (∀ r, word xs r ∈ coords) ∧ profiles (word xs) = xs := by
  have u (r : Fin xs.length) : word xs r ∈ coords ∧ point (word xs r) = xs.get r := by
    obtain ⟨t,ht,e⟩ := h _ (List.get_mem xs r)
    change read (xs.get r) ∈ coords ∧ point (read (xs.get r)) = _
    rw [← e,inverse ht]
    exact ⟨ht,rfl⟩
  exact ⟨fun r ↦ (u r).1,by rw [profiles,show point ∘ word xs = xs.get from
    funext fun r ↦ (u r).2,List.ofFn_get]⟩

private def policy (p : WFA.Policy ℝ c) : Policy D :=
  fun xs _ y ↦ (p xs.length (word xs) (WFA.run p (word xs)) (read y)).1

private theorem actual (p : WFA.Policy ℝ c) (xs) :
    run (policy p) xs = proj (WFA.run p (word xs)) := by
  induction xs with
  | nil => simp [run,proj]
  | cons y xs ih =>
    rw [run,word_cons,WFA.run_push,proj_push,ih]
    rfl

private theorem legal (hp : WFA.Legal p) : Legal c (policy p) :=
  fun xs hn ↦ by rw [actual]; exact fits (hp _ hn)

/-- Every slot strategy induces a causal strategy for the game on distance rows. -/
theorem five_lower {p : WFA.Policy ℝ (supply k)} (hk : 0 < k)
    (h : WinsAt (supply k) p R) : rate true k ≤ R := by
  apply lower hk (p := policy p)
  intro xs hs hn
  refine ⟨legal h.1 _ hn,?_⟩
  intro b he hf
  obtain ⟨A,ha,ea⟩ := lift hf he
  obtain ⟨u,w⟩ := correct hs
  have g := h.2 _ _ u _ ha
  rw [← project,← project,w,ea,← actual] at g
  exact g

private def Best (c : Supply 3) (xs : List (Request D)) (a : List (Fin 3))
    (y : Request D) (i : Fin 3) :=
  i ∈ c.free a ∧ ∃ u, c.Fits u ∧ u.length = (y::xs).length ∧
    (∀ l, u.count l = (i::a).count l) ∧
    ∀ j ∈ c.free a, ∀ b : List (Fin 3), b.length = (y::xs).length →
      (∀ l, b.count l = (j::a).count l) →
      y.x i + cost (y::xs) u ≤ y.x j + cost (y::xs) b

private theorem transition (hp : WFA.Minimizes 1 coord p) (hs : Allowed fivePoints (y::xs))
    (hn : xs.length < c.total) :
    Best c xs (run (policy p) xs) y (policy p xs (run (policy p) xs) y) := by
  let z := word xs
  let A := WFA.run p z
  let t := read y
  let i := p _ z A t
  have ha : Injective A := hp.legal z hn.le
  have hi : i ∉ WFA.used A := (hp z hn t).1
  have h := WFA.inj_push.mpr ⟨hi,ha⟩
  have f := fits h i.1
  rw [proj_push,List.count_cons_self] at f
  obtain ⟨M,hm,em,d⟩ := WFA.attain_W coord (WFA.push t z) h
  have ex : profiles (WFA.push t z) = y :: xs := by
    have g := (correct hs).2
    rw [word_cons] at g
    exact g
  have ey : point t = y := by
    rw [profiles,cons] at ex
    exact (List.cons.inj ex).1
  rw [actual]
  refine ⟨Supply.mem_free.mpr f,proj M,fits hm,by simp [proj],?_,?_⟩
  · intro l
    rw [← counts_eq hm,em,counts_eq h,proj_push]
    rfl
  intro j hj b hb he
  obtain ⟨u,hu,rfl⟩ := free ha hj
  have H := WFA.inj_push.mpr ⟨hu,ha⟩
  obtain ⟨B,hB,eb⟩ := lift (a := b) (c := c) (by
    intro l
    rw [he]
    exact (fits ha |>.cons hj) l) hb
  have l := WFA.Load.work_load (v := coord) (x := WFA.push t z) H hB (by
    funext w
    rw [WFA.Load.load_count H,WFA.Load.load_count hB]
    change (proj _).count w = (proj B).count w
    rw [proj_push,eb,he])
  have g := (hp z hn t).2 u hu
  rw [WFA.score,WFA.score,one_mul,one_mul,← WFA.used_push,← WFA.used_push,← d,l] at g
  have r := g.trans (add_le_add_right (WFA.W_le hB) _)
  rw [← project,← project,ex,eb] at r
  change (point t).x i.1 + _ ≤ (point t).x u.1 + _ at r
  rw [ey] at r
  exact r

private abbrev guard (k : ℕ) := defend true k
private abbrev move (k : ℕ) (xs : List (Request D)) (y : Request D) :=
  guard k xs (run (guard k) xs) y

private theorem mem (h : Legal c (D := D) (p := guard k)) (hn : xs.length < c.total) :
    move k xs y ∈ c.free (run (guard k) xs) := by
  have d := h (y::xs) hn (move k xs y)
  change (move k xs y :: run (guard k) xs).count (move k xs y) ≤ _ at d
  rw [List.count_cons_self] at d
  exact Supply.mem_free.mpr d

private theorem strict (hy : y ∈ fivePoints) (h0 : 0 ∈ (supply k).free a)
    (hj : j ∈ (supply k).free a)
    (u : ∀ l ∈ (supply k).free a, y.x i ≤ y.x l)
    (e : y.x j ≤ y.x i) : j = i := by
  rcases classify hy with d|⟨l,hl,d⟩
  · have f (w : Fin 3) (h : y.x w ≤ y.x 0) : w = 0 := by
      by_contra g
      exact (detail d g).2.1.not_ge h
    exact (f _ (e.trans (u _ h0))).trans (f _ (u _ h0)).symm
  subst y
  have f (w : Fin 3) (hw : w ∈ (supply k).free a)
      (h : (D.row l).x w ≤ (D.row l).x i) : w = i := by
    have g : D.d l w ≤ D.d l i := h
    by_cases hi' : i = l
    · rw [hi',D.self] at g
      exact (show w = l by by_contra ne; exact (D.pos _ _ (Ne.symm ne)).not_ge g).trans hi'.symm
    have d0 : D.d l i ≤ D.d l 0 := u _ h0
    rw [D.symm l 0,center hl] at d0
    have no : l ∉ (supply k).free a := by
      intro t
      exact (D.pos _ _ (Ne.symm hi')).not_ge ((u l t).trans_eq (D.self l))
    have z (s) (ne : s ≠ l) (h : D.d l s ≤ 4) : s = 0 := by
      by_contra bad
      rw [apart hl bad (Ne.symm ne)] at h
      linarith
    exact (z _ (fun e ↦ no (e ▸ hw)) (g.trans d0)).trans (z _ hi' d0).symm
  exact f _ hj e

private def Prices (k : ℕ) (a : List (Fin 3)) (f : Fin 3 → ℝ) :=
  f 0 = 0 ∧ ∀ j, 0 ≤ f j ∧ f j ≤ 4 ∧
    (j ≠ 0 → j ∉ (supply k).free a → f j = 4)

private theorem priced (hy : y ∈ fivePoints) (h0 : 0 ∈ (supply k).free a)
    (u : ∀ l ∈ (supply k).free a, y.x i ≤ y.x l)
    {f} (hf : Prices k (i::a) f) (j : Fin 3) : y.x i + f i ≤ y.x j + f j := by
  have r := hf.1
  have s := hf.2 i
  have t := hf.2 j
  have h := u _ h0
  rcases classify hy with d|⟨l,hl,d⟩
  · have e : i = 0 := by by_contra g; exact (detail d g).2.1.not_ge h
    subst i
    by_cases g : j = 0
    · exact g ▸ le_rfl
    linarith [(detail d g).2.1]
  subst y
  change D.d l i + f i ≤ D.d l j + f j
  have a0 : D.d l 0 = 4 := (D.symm _ _).trans (center hl)
  have b : D.d l i ≤ 4 := h.trans_eq a0
  have low : 4 ≤ D.d l j + f j := by
    by_cases e : j = l
    · subst j
      rw [D.self,zero_add]
      by_cases g : l ∈ (supply k).free a
      · have d' : i = l := by
          by_contra ne
          exact (D.pos _ _ (Ne.symm ne)).not_ge ((u l g).trans_eq (D.self l))
        subst i
        exact (t.2.2 hl (by simp [supply,hl])).ge
      exact (t.2.2 hl (fun w ↦ g (earlier w))).ge
    by_cases g : j = 0
    · rw [g,a0,r,add_zero]
    rw [apart hl g (Ne.symm e)]
    linarith
  apply le_trans _ low
  by_cases g : i = 0
  · rw [g,a0,r,add_zero]
  by_cases e : i = l
  · rw [e,D.self]; subst i; linarith
  rw [apart hl g (Ne.symm e)] at b
  linarith

private theorem rows_min (hk : 0 < k) (hu : Allowed fivePoints xs)
    (hn : xs.length ≤ k) {f} (hf : Prices k (run (guard k) xs) f)
    (hb : b.length = xs.length) :
    cost xs (run (guard k) xs) + bill f (run (guard k) xs) ≤ cost xs b + bill f b := by
  induction xs generalizing b with
  | nil => simp [run,show b = [] by simpa using hb]
  | cons y xs ih =>
    cases b with
    | nil => simp at hb
    | cons j b =>
      obtain ⟨hy,hs⟩ := allowed_cons.mp hu
      have hc : 0 ∈ (supply k).free (run (guard k) xs) := available hk (by simpa using hn)
      have u := priced hy hc (i := move k xs y) (fun _ ↦ standard hc) hf j
      have d := ih hs (by simp at hn; omega) (by
        refine ⟨hf.1,fun j ↦ ⟨(hf.2 j).1,(hf.2 j).2.1,fun e g ↦ ?_⟩⟩
        exact (hf.2 j).2.2 e (fun w ↦ g (earlier w))) (by simpa using hb : b.length = xs.length)
      rw [run,cost,cost,Exhaustion.bill_cons,Exhaustion.bill_cons]
      unfold move at u
      linarith only [d,u]

private theorem cheapest (hk : 0 < k) (hu : Allowed fivePoints (y::xs))
    (hc : 0 ∈ (supply k).free (run (guard k) xs)) (hn : xs.length ≤ k)
    (hb : b.length = (y::xs).length) (h : (supply k).Fits b) :
    cost (y::xs) (run (guard k) (y::xs)) ≤ cost (y::xs) b := by
  let a := run (guard k) (y::xs)
  let f : Fin 3 → ℝ := fun j ↦ if j = 0 ∨ j ∈ (supply k).free a then 0 else 4
  have hf : Prices k a f := by
    refine ⟨by simp [f],fun j ↦ ?_⟩
    unfold f
    split <;> grind
  have less : bill f b ≤ bill f a := by
    apply sum_le_sum
    intro j _
    unfold f
    split
    · simp
    next g =>
      have d : ¬ a.count j < (supply k).cap j := by simpa using (not_or.mp g).2
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h j).trans (le_of_not_gt d))
        (by norm_num)
  obtain ⟨hy,hs⟩ := allowed_cons.mp hu
  cases b with
  | nil => simp at hb
  | cons j b =>
    have u := priced hy hc (i := move k xs y) (fun _ ↦ standard hc) hf j
    have d := rows_min hk hs hn (f := f) (by
      refine ⟨hf.1,fun j ↦ ⟨(hf.2 j).1,(hf.2 j).2.1,fun e g ↦ ?_⟩⟩
      exact (hf.2 j).2.2 e (fun w ↦ g (earlier w))) (by simpa using hb : b.length = xs.length)
    unfold a at less
    rw [run,Exhaustion.bill_cons,Exhaustion.bill_cons] at less
    rw [run,cost,cost]
    unfold move at u
    linarith only [d,u,less]

variable {P : WFA.Policy ℝ (supply k)}

private theorem agree (hp : WFA.Minimizes 1 coord P) (hk : 0 < k)
    (hu : Allowed fivePoints (y::xs)) (hn : xs.length ≤ k)
    (e : run (policy P) xs = run (guard k) xs)
    (hc : 0 ∈ (supply k).free (run (guard k) xs)) :
    run (policy P) (y::xs) = run (guard k) (y::xs) := by
  have h := transition hp hu (by rw [total hk]; omega)
  rw [e] at h
  obtain ⟨hi,u,hf,he,_,h⟩ := h
  have hm : move k xs y ∈ (supply k).free (run (guard k) xs) :=
    mem (Five.legal _ _) (by rw [total hk]; omega)
  have d := h _ hm (run (guard k) (y::xs)) (run_length _ _) (fun _ ↦ rfl)
  rw [run,run,e]
  congr 1
  exact strict (allowed_cons.mp hu).1 hc hi (fun _ ↦ standard hc)
    (by unfold move at d; linarith only [d,cheapest hk hu hc hn he hf])

private theorem initial (hp : WFA.Minimizes 1 coord P) (hk : 0 < k)
    (hu : Allowed fivePoints xs) (hn : xs.length ≤ k) :
    run (policy P) xs = run (guard k) xs := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    apply agree hp hk hu (by simp at hn; omega)
    · exact ih (allowed_cons.mp hu).2 (by simp at hn; omega)
    exact available hk (by simpa using hn)

private def price (l : Fin 3) (L : ℝ) (j : Fin 3) :=
  if j = 0 then 0 else if j = l then L else 2

private theorem floor_cost (hu : ∀ z ∈ xs, Interior z) (hn : a.length = xs.length)
    (l : Fin 3) (L : ℝ) (hL : L = 2 ∨ (L = 4 ∧ votes l xs = 0)) :
    mass xs + bill (price l L) a ≤ cost xs a := by
  induction xs generalizing a with
  | nil => simp [mass,bill,cost,show a = [] by simpa using hn]
  | cons x xs ih =>
    cases a with
    | nil => simp at hn
    | cons i a =>
      have h := hu x (by simp)
      have step : x.x 0 + price l L i ≤ x.x i := by
        by_cases hi : i = 0
        · simp [hi,price]
        have d := (detail h hi).1
        have v : vote i x ≤ 1 := by unfold vote; split <;> norm_num
        rw [price,ite_eq_right hi]
        split
        next e =>
          subst i
          rcases hL with rfl|⟨rfl,g⟩
          · linarith
          rw [votes] at g
          linarith [votes_pos l xs]
        linarith
      have next : L = 2 ∨ (L = 4 ∧ votes l xs = 0) := by
        rcases hL with e|⟨e,g⟩
        · exact Or.inl e
        rw [votes] at g
        exact Or.inr ⟨e,by linarith [vote_pos l x,votes_pos l xs]⟩
      have u := ih (fun z hz ↦ hu z (List.mem_cons_of_mem _ hz))
        (by simpa using hn : a.length = xs.length) next
      rw [mass,Exhaustion.bill_cons,cost]
      linarith

private theorem comparison (hk : 0 < k) (hl : l ≠ 0) (hn : xs.length = k+1)
    (hu : ∀ z ∈ xs, Interior z) (ha : (supply k).Fits (j::a)) (he : a.length = xs.length) :
    mass xs + 2 + extra l xs ≤ cost xs a + price l (extra l xs) j := by
  let L := extra l xs
  have h : L = 2 ∨ (L = 4 ∧ votes l xs = 0) := by unfold L extra; split <;> simp_all
  have u := floor_cost hu he l L h
  have g := ha.full (by rw [List.length_cons,he,hn,total hk])
  have e : bill (price l L) (j::a) = 2 + L := by
    rcases endpoints hl with rfl | rfl <;>
      simp [bill,g,price,cap hk,Fin.sum_univ_succ,add_comm]
  rw [Exhaustion.bill_cons] at e
  change mass xs + 2 + L ≤ cost xs a + price l L j
  linarith only [e,u]

private theorem witness (hl : l ≠ 0) (hu : ∀ z ∈ xs, Interior z)
    (h : 1 ≤ votes l xs) :
    ∃ b : List (Fin 3), b.length = xs.length ∧ cost xs b = mass xs + 2 ∧
      ∀ j : Fin 3, b.count j = (if l = j then 1 else 0) +
        (if j = 0 then xs.length - 1 else 0) := by
  induction xs with
  | nil => simp [votes] at h; linarith
  | cons y xs ih =>
    have u := hu y (by simp)
    rw [votes] at h
    by_cases g : vote l y = 0
    · obtain ⟨b,he,hb,hc⟩ :=
        ih (fun z hz ↦ hu _ (List.mem_cons_of_mem _ hz)) (by linarith)
      have pos : 0 < xs.length := by
        cases xs
        · simp [votes,g] at h
          linarith
        simp
      refine ⟨0::b,by simp [he],by rw [cost,mass,hb]; ring,fun j ↦ ?_⟩
      rw [List.count_cons,hc,List.length_cons]
      simp only [beq_iff_eq]
      split_ifs <;> grind
    have d := (detail u hl).1
    have v : vote l y = 1 := by unfold vote at *; split <;> grind
    refine ⟨l :: List.replicate xs.length 0,by simp,?_,fun j ↦ ?_⟩
    · have e : cost xs (List.replicate xs.length 0) = mass xs := by
        clear ih hu h
        induction xs with
        | nil => rfl
        | cons z xs ih => rw [List.length_cons,List.replicate_succ,cost,mass,ih]
      rw [mass,cost,d,v,e]
      ring
    rw [List.count_cons,List.count_replicate,List.length_cons]
    simp only [beq_iff_eq]
    split_ifs <;> grind

private theorem critical_slot (hk : 0 < k) (hn : xs.length = k)
    (hu : ∀ z ∈ y::xs, Interior z) (g : Best (supply k) xs a y i)
    (ha : (supply k).Fits a) (hz : a.count 0 = a.length) (he : a.length = k)
    (hi : i ≠ 0) (hl : l ≠ 0) (hf : l ∈ (supply k).free (i::a)) (ne : i ≠ l) :
    mass (y::xs) + 12 - 2 * vote i y ≤
      rate true k * (mass (y::xs) + extra l (y::xs)) := by
  have v := vote_pos i y
  have m := mass_pos (y::xs)
  rcases vote_gap l (y::xs) with h|h
  · rw [extra,ite_eq_left h]
    linarith [mul_le_mul_of_nonneg_right (rate_ge true k)
      (by linarith : 0 ≤ mass (y::xs)+4)]
  rw [extra,ite_eq_right (show votes l (y::xs) ≠ 0 by linarith)]
  obtain ⟨b,hb,costb,eb⟩ := witness hl hu h
  obtain ⟨fi,u,_,eu,eq,best⟩ := g
  have fit : (supply k).Fits (l::u) := by
    intro j
    rw [List.count_cons,eq,← List.count_cons]
    exact ((ha.cons fi).cons hf) j
  have low := comparison hk hi (by simp [hn] : (y::xs).length = k+1) hu fit eu
  rw [price,ite_eq_right hl,ite_eq_right (Ne.symm ne)] at low
  have up := best l (earlier hf) b hb (by
    intro j
    rw [eb,List.count_cons,List.length_cons,hn]
    have eqc : a.count j = if j = 0 then k else 0 := by
      by_cases e : j = 0
      · simpa [e,he] using hz
      rw [ite_eq_right e]
      exact List.count_eq_zero.mpr fun hj ↦ e (List.count_eq_length.mp hz j hj).symm
    rw [eqc]
    simp only [beq_iff_eq]
    split_ifs <;> omega)
  rw [costb,(detail (hu _ (by simp)) hi).1,(detail (hu _ (by simp)) hl).1] at up
  have a : 1 ≤ votes i (y::xs) ∧ vote l y ≤ vote i y := by
    unfold extra at low
    have p := vote_pos l y
    have vv : vote i y ≤ 1 := by unfold vote; split <;> norm_num
    split at low
    next e =>
      rw [votes] at e
      linarith [votes_pos i xs]
    exact ⟨(vote_gap _ _).resolve_left (by assumption),by linarith⟩
  have d := split_mass hu hi hl ne
  by_cases one : k = 1
  · rw [show rate true k = 3 by simp [rate,one]]
    have r : vote i y = 1 := by
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (hn.trans one)
      have s := hu x (by simp)
      have b : votes i [x] + votes l [x] ≤ 1 := by
        rw [split_mass (by simpa) hi hl ne]
        rcases s with rfl|rfl|rfl <;> norm_num [mass,row,point,arrival,sites,coord,Real.dist_eq]
      by_contra bad
      have e : vote i y = 0 := by unfold vote at *; split <;> grind
      rw [votes] at h
      rw [votes] at a
      linarith
    linarith
  rw [show rate true k = 7/2 by simp [rate,one]]
  linarith

private theorem special (hk : 0 < k) (hn : xs.length = k) (hu : ∀ z ∈ y::xs, Interior z)
    (hi : i ≠ 0) (hl : l ≠ 0) (ne : i ≠ l) (z : Request D)
    (crit : mass (y::xs) + 12 - 2 * vote i y ≤
      rate true k * (mass (y::xs) + extra l (y::xs)))
    (ha : (supply k).Fits (j::a)) (he : a.length = (y::xs).length) :
    z.x l + (y.x i + mass xs) ≤ rate true k * cost (z::y::xs) (j::a) := by
  have f := comparison hk hl (by simp [hn] : (y::xs).length = k+1) hu ha he
  have d := (detail (hu y (by simp)) hi).1
  have g : y.x i + mass xs = mass (y::xs) + 4 - 2 * vote i y := by
    rw [mass,d]; ring
  have v := vote_pos i y
  have m := mass_pos (y::xs)
  have r := rate_ge true k
  have u : 1 ≤ rate true k := by linarith
  have lz := mul_le_mul_of_nonneg_right u (z.nonneg j)
  have xz := z.upper l j
  have w := mul_le_mul_of_nonneg_right r (nonneg (y::xs) a)
  rw [cost,g]
  by_cases h : j = i
  · subst j
    rw [price,ite_eq_right hi,ite_eq_right ne] at f
    rw [apart hi hl ne] at xz
    have ub : mass (y::xs) + extra l (y::xs) ≤ cost (y::xs) a := by linarith
    linarith only [crit,lz,xz,
      mul_le_mul_of_nonneg_left ub (by linarith : 0 ≤ rate true k)]
  by_cases hj : j = 0
  · subst j
    rw [center hl] at xz
    rw [price,ite_eq_left rfl] at f
    have q : 2 ≤ extra l (y::xs) := by unfold extra; split <;> norm_num
    linarith only [q,f,m,v,lz,xz,w]
  have h' : j = l := by omega
  subst j
  rw [price,ite_eq_right hl,ite_eq_left rfl] at f
  linarith

private theorem local_cover (hi : x.x i = 0) (hr : 1 ≤ R) (l) :
    Covers D R l i x := by
  intro j
  have g := x.lower j i
  linarith [D.tri l j i,mul_le_mul_of_nonneg_right hr (x.nonneg j)]

private theorem interior_floor (h : ∀ z ∈ xs, Interior z) (he : a.length = xs.length) :
    mass xs ≤ cost xs a := by
  induction xs generalizing a with
  | nil => simp [mass,cost]
  | cons y xs ih =>
    cases a with
    | nil => simp at he
    | cons i a =>
      rw [mass,cost]
      apply add_le_add _ (ih (fun z hz ↦ h _ (List.mem_cons_of_mem _ hz)) (by simpa using he))
      by_cases g : i = 0
      · rw [g]
      exact (detail (h _ (by simp)) g).2.1.le

private theorem last_pair (hp : WFA.Minimizes 1 coord P) (hk : 0 < k)
    (hn : xs.length = k) (hu : Allowed fivePoints (y::xs))
    (hl : l ∈ (supply k).free (run (policy P) (y::xs))) :
    Rows D (rate true k) l (y::xs) (run (policy P) (y::xs)) ∨
      ∀ (z : Request D) (j : Fin 3) (b : List (Fin 3)), (supply k).Fits (j::b) →
        b.length = (y::xs).length →
        z.x l + cost (y::xs) (run (policy P) (y::xs)) ≤ rate true k * cost (z::y::xs) (j::b) := by
  let a := run (guard k) xs
  have ha : a.length = k := (run_length _ _).trans hn
  obtain ⟨hy,hs⟩ := allowed_cons.mp hu
  have e := initial hp hk hs hn.le
  have g := transition hp hu (by rw [total hk]; omega)
  rw [e] at g
  let i := policy P xs a y
  have f : run (policy P) (y::xs) = i::a := by rw [run,e]
  have hf : l ∈ (supply k).free (i::a) := f ▸ hl
  have old := normal_rows (history := true) hk hn.le hs (earlier hf)
  by_cases hc : 0 ∈ (supply k).free a
  · left
    have w := agree hp hk hu hn.le e hc
    rw [w] at hl ⊢
    rw [run] at hl
    rw [run,Rows]
    exact ⟨normal hy hc (earlier hl),old⟩
  obtain ⟨hz,free'⟩ := after hk hc ha.le
  obtain ⟨prev,u⟩ := flat (history := true) hk hn.le hs (List.count_eq_length.mp hz)
  rw [f]
  rcases classify hy with d|⟨j,hj,rfl⟩
  · right
    have hh := List.forall_mem_cons.mpr ⟨d,prev⟩
    have hi : i ≠ 0 := fun t ↦ hc (t ▸ (show i ∈ (supply k).free a from g.1))
    have h0 : l ≠ 0 := fun t ↦ hc (t ▸ earlier hf)
    have ne : i ≠ l := by
      intro eq
      rw [Supply.mem_free,eq,List.count_cons_self,cap hk,ite_eq_right h0] at hf
      omega
    have cr := critical_slot hk hn hh g (Five.legal true k xs (by rw [total hk]; omega))
      hz ha hi h0 hf ne
    intro z j b hb he
    rw [cost,show cost xs a = mass xs from u]
    exact special hk hn hh hi h0 ne z cr hb he
  left
  rw [Rows]
  refine ⟨local_cover ?_ (by linarith [rate_ge true k]) _,old⟩
  obtain ⟨_,b,_,hb,_,best⟩ := g
  have memj : j ∈ (supply k).free a := by
    rw [free',mem_insert,mem_singleton]
    exact endpoints hj
  have v := best _ memj (j::a) (by simp [ha,hn]) (fun _ ↦ rfl)
  cases b with
  | nil => simp at hb
  | cons r b =>
    have l := interior_floor (a := b) prev (by simpa using hb)
    rw [cost,cost,show cost xs a = mass xs from u,show (D.row j).x j = 0 from D.self _] at v
    apply le_antisymm _ ((D.row j).nonneg _)
    change (D.row j).x i + _ ≤ _ at v
    linarith [(D.row j).nonneg r]

private theorem game (hp : WFA.Minimizes 1 coord P) (hk : 0 < k) :
    Wins (supply k) fivePoints (policy P) (rate true k) := by
  apply of_full homes (legal hp.legal)
  intro w hs hn b hb hf
  have len := hn.trans (total hk)
  obtain _|⟨z,w⟩ := w
  · simp at len
  obtain _|⟨y,xs⟩ := w
  · simp at len
  have hx : xs.length = k := by simp at len; omega
  have hr := legal hp.legal _ hn.le
  let l := policy P (y::xs) (run (policy P) (y::xs)) z
  have h := hr l
  change (l :: run (policy P) (y::xs)).count l ≤ _ at h
  rw [List.count_cons_self] at h
  have hl : l ∈ (supply k).free (run (policy P) (y::xs)) := Supply.mem_free.mpr h
  rcases last_pair hp hk hx (allowed_cons.mp hs).2 hl with g|g
  · apply cancel (k := l) _ hr hf ((run_length _ _).trans hn) hb hn
    rw [run,Rows]
    exact ⟨last_covers (by linarith [rate_ge true k]) l _,g⟩
  cases b with
  | nil => simp at hb
  | cons j b => exact g z j b hf (by simpa using hb)

private theorem replay (z : Fin n → ℝ) (h : ∀ r, z r ∈ coords) :
    run (policy p) (profiles z) = proj (WFA.run p z) := by
  have general (xs : List (Request D)) (e : xs.length = n)
      (eq : ∀ r, word xs r = z (Fin.cast e r)) :
      run (policy p) xs = proj (WFA.run p z) := by
    subst n
    have u : word xs = z := funext eq
    rw [actual,u]
  apply general _ (List.length_ofFn)
  intro r
  simp [word,inverse (h _)]
  rfl

/-- Every minimizing tie has the unrestricted value on the five allowed coordinates. -/
theorem five_upper (hk : 0 < k) (hp : WFA.Minimizes 1 coord P) :
    WinsAt (supply k) P (rate true k) := by
  refine ⟨hp.legal,?_⟩
  intro n z hz A ha
  have h : Allowed fivePoints (profiles z) := by
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨z i,hz _,rfl⟩
  have g := (game hp hk _ h (by simpa only [profiles,List.length_ofFn] using WFA.room ha)).2
    (proj A) (by simp [proj,profiles]) (fits ha)
  rw [replay z hz,project,project] at g
  exact g

end OnlineTransportation.Game.Five.Slots
