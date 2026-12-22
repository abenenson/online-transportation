module

public import OnlineTransportation.LineWitness
public import Mathlib.Analysis.Real.Sqrt

/-!
# Four sites at a large finite work weight

Use the alternating requests of Nicoletti, Peserico and Scquizzato, §2.
The column prices certify strict score margins for finite weights.
`finite_loss` fixes one word for all policies. `growth` chooses capacities as a function
of the weight, and `unbounded` rules out a constant uniform in both parameters.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.Four
open Function Finset

open Active
variable {k n : ℕ} {γ ε δ u : ℝ} {b : Bool}

/-- Two inner singletons and k+1 outer slots on each side. -/
def stock (k : ℕ) : Supply 4 :=
  ⟨![1,1,k+1,k+1], by intro i; fin_cases i <;> simp⟩

/-- Total length of the alternating example. -/
def length (k : ℕ) := 2*k+4

/-- False stands for the left side. -/
def inner (s : Bool) : Fin 4 := if s then 1 else 0

/-- Outer label on the indicated side. -/
def outer (s : Bool) : Fin 4 := if s then 3 else 2

/-- Locations in inner pair, outer pair order. -/
def sites (δ : ℝ) : Fin 4 → ℝ := ![-1,1,-1-2*δ,1+2*δ]

/-- Side request, with u equal to the number of previous arrivals times ε. -/
def ask (δ u : ℝ) (s : Bool) := if s then 1+δ-2*u else -(1+δ-2*u)

/-- Tight for the central request at either inner site and for each latest
side request at both sites on that side. -/
def price (ε u : ℝ) (s : Bool) : Fin 4 → ℝ :=
  ![1-ε,1+ε,1-ε+4*(if s then u-ε else u),1+ε+4*(if s then u else u-ε)]

private def tight (v q : Fin 4 → ℝ) (z : ℝ) (i : Fin 4) :=
  ∀ j, dist z (v i) - q i ≤ dist z (v j) - q j

private structure Bounds (ε δ u : ℝ) : Prop where
  pos : 0 < ε
  first : ε ≤ u
  low : 2*u ≤ δ
  high : δ ≤ 1/8

private theorem center (h : Bounds ε δ u) (s a : Bool) :
    tight (sites δ) (price ε u s) (-ε) (inner a) := by
  obtain ⟨p,e,l,d⟩ := h
  intro j
  cases s <;> cases a <;> fin_cases j <;>
    norm_num [sites,price,inner,Real.dist_eq,abs_le,abs_of_nonneg,abs_of_nonpos] <;>
    grind [abs_eq_max_neg]

private theorem latest (h : Bounds ε δ u) (s : Bool) :
    tight (sites δ) (price ε u s) (ask δ u s) (inner s) := by
  obtain ⟨p,e,l,d⟩ := h
  intro j
  cases s <;> fin_cases j <;>
    norm_num [sites,price,inner,ask,Real.dist_eq,abs_eq_max_neg] <;> grind

private theorem older (h : Bounds ε δ u) (s a : Bool) {w : ℝ}
    (hw : 0 ≤ w) (he : w ≤ u-ε) :
    tight (sites δ) (price ε u s) (ask δ w a) (outer a) := by
  obtain ⟨p,e,l,d⟩ := h
  intro j
  cases s <;> cases a <;> fin_cases j <;>
    norm_num [sites,price,outer,ask,Real.dist_eq,abs_eq_max_neg] <;> grind

private theorem across (h : Bounds ε δ u) (s : Bool) :
    2 ≤ dist (ask δ u s) (sites δ (outer (!s))) ∧
    dist (ask δ u s) (sites δ (outer (!s))) < 4 ∧
    dist (ask δ u s) (sites δ (inner s)) ≤ 2*δ ∧
    dist (ask δ u s) (sites δ (outer s)) ≤ 2*δ ∧
    price ε u s (outer (!s)) + 2*ε ≤ price ε u s (outer s) := by
  obtain ⟨p,e,l,d⟩ := h
  cases s <;> norm_num [sites,price,inner,outer,ask,Real.dist_eq,abs_eq_max_neg] <;> grind

variable {c : Supply 4} {x : Fin n → ℝ} {p : Policy ℝ c} {v q : Fin 4 → ℝ}

/-- A price gap gives a lower bound on the work gap against each other free label. -/
private theorem dual {i j : Slot c} {A : Finset (Slot c)} {a b : Fin n → Slot c}
    (ha : Injective a) (ua : used a = insert i A) (hi : i ∉ A)
    (hb : Injective b) (ub : used b = insert j A) (hj : j ∉ A)
    (good : ∀ r, tight v q (x r) (a r).1) :
    cost v x a + q j.1 ≤ cost v x b + q i.1 := by
  have e := sum_le_sum (s := univ) fun r _ ↦ good r (b r).1
  have f (a : Fin n → Slot c) (ha : Injective a) (k : Slot c)
      (he : used a = insert k A) (hk : k ∉ A) :
      ∑ r, q (a r).1 = q k.1 + ∑ t ∈ A, q t.1 := by
    have h := congrArg (fun B : Finset (Slot c) ↦ ∑ t ∈ B, q t.1) he
    simpa only [used,sum_image ha.injOn,sum_insert hk] using h
  rw [sum_sub_distrib,sum_sub_distrib,f a ha i ua hi,f b hb j ub hj] at e
  unfold cost
  linarith only [e]

private theorem force (hg : 0 ≤ γ) (hp : Minimizes γ v p) (hn : n < c.total)
    (y : ℝ) (i : Slot c) (hi : i ∉ used (run p x)) (q : Fin 4 → ℝ)
    (a : Fin (n+1) → Slot c) (ha : Injective a)
    (hu : used a = insert i (used (run p x)))
    (good : ∀ r, tight v q (push y x r) (a r).1)
    (win : ∀ j : Slot c, j ∉ used (run p x) → i.1 ≠ j.1 →
      dist y (v i.1) + γ*q i.1 < dist y (v j.1) + γ*q j.1) :
    (p n x (run p x) y).1 = i.1 ∧ Line.Strict γ v p x y := by
  have best := hp x hn y
  have h (j : Slot c) (hj : j ∉ used (run p x)) (ne : i.1 ≠ j.1) :
      score γ v x (used (run p x)) y i < score γ v x (used (run p x)) y j := by
    obtain ⟨b,hb,ub,e⟩ := attain_W v (push y x) (inj_push.mpr ⟨hj,hp.legal x hn.le⟩)
    rw [used_push] at ub e
    have l := dual ha hu hi hb ub hj good
    have u := W_le (v := v) (x := push y x) ha
    rw [hu] at u
    unfold score
    rw [← e]
    linarith only [win j hj ne,mul_le_mul_of_nonneg_left l hg,mul_le_mul_of_nonneg_left u hg]
  have eq : (p n x (run p x) y).1 = i.1 := by
    by_contra g
    exact (h _ best.1 (Ne.symm g)).not_ge (best.2 i hi)
  refine ⟨eq,fun j hj g ↦ (best.2 i hi).trans_lt (h j hj ?_)⟩
  rwa [← eq]

/-- The finite-weight regime with capacity dependence explicit. -/
structure Regime (k : ℕ) (γ ε δ : ℝ) : Prop where
  pos : 0 < ε
  weight : γ * ε = 2
  spread : 2 * (length k : ℝ) * ε ≤ δ
  budget : (length k : ℝ) * δ ≤ 1/4

private theorem Regime.gamma (h : Regime k γ ε δ) : 0 ≤ γ :=
  nonneg_of_mul_nonneg_left (by rw [h.weight]; norm_num) h.pos

private theorem Regime.bounds (h : Regime k γ ε δ) (l : 1 ≤ n) (r : n ≤ length k) :
    Bounds ε δ (n*ε) := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast l
  have d : (n:ℝ) ≤ length k := by exact_mod_cast r
  have e := mul_le_mul_of_nonneg_right d h.pos.le
  have p := h.pos
  have q := h.spread
  have o : 0 < δ := lt_of_lt_of_le (by unfold length; positivity) q
  have v : (2:ℝ) ≤ length k := by unfold length; push_cast; linarith
  exact ⟨p,le_mul_of_one_le_left p.le a,by linarith,
    by linarith [mul_le_mul_of_nonneg_right v o.le,h.budget]⟩

private theorem total (k : ℕ) : (stock k).total = length k := by
  simp [Supply.total,stock,Fin.sum_univ_succ,length]
  omega

private def mid (k : ℕ) (s : Bool) : Slot (stock k) :=
  ⟨inner s,⟨0,(stock k).pos _⟩⟩

private theorem unique {i : Slot (stock k)} {s : Bool} (e : i.1 = inner s) : i = mid k s := by
  obtain ⟨j,u⟩ := i
  change j = inner s at e
  subst j
  cases s <;> exact congrArg (Sigma.mk _) (Subsingleton.elim (α := Fin 1) u _)

private theorem distinct (k : ℕ) (s : Bool) : mid k s ≠ mid k (!s) := by
  intro h
  have e := congrArg Sigma.fst h
  cases s <;> simp [mid,inner] at e

private def vacant (A : Finset (Slot (stock k))) (s : Bool) :=
  (univ.filter (fun i : Slot (stock k) ↦ i.1 = outer s)) \ A

private theorem empty_vacant (k : ℕ) (s : Bool) :
    (vacant (k := k) ∅ s).card = k+1 := by
  let j := outer s
  have e : vacant (k := k) ∅ s =
      (univ : Finset (Fin ((stock k).cap j))).image (Sigma.mk j) := by
    ext ⟨l,i⟩
    simp only [vacant,sdiff_empty,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro (rfl : l = _)
      exact ⟨i,rfl⟩
    rintro ⟨u,h⟩
    exact (congrArg Sigma.fst h).symm
  rw [e,card_image_of_injective _ (by intro a b h; simpa using h),card_univ,Fintype.card_fin]
  cases s <;> rfl

private theorem free {s : Bool} {i : Slot (stock k)}
    {A : Finset (Slot (stock k))}
    (hi : i ∉ insert (mid k s) (insert (mid k (!s)) A)) :
    i.1 = outer s ∨ i.1 = outer (!s) := by
  simp only [mem_insert,not_or] at hi
  have e : i.1 ≠ inner s := fun h ↦ hi.1 (unique h)
  have u : i.1 ≠ inner (!s) := fun h ↦ hi.2.1 (unique h)
  cases s <;> simp [inner,outer] at * <;> omega

private theorem not_mid {s : Bool} {i : Slot (stock k)}
    (hi : i.1 = outer s) (a : Bool) : i ≠ mid k a := by
  rintro rfl
  cases s <;> cases a <;> simp [mid,outer,inner] at hi

private def Past (ε δ : ℝ) (x : Fin n → ℝ) (A : Finset (Slot (stock k))) :=
  ∀ a : Bool, ∃ M : Fin n → Slot (stock k), Injective M ∧
    used M = insert (mid k a) A ∧ cost (sites δ) x M ≤ 1+ε+(n-1:ℝ)*(2*δ) ∧
    ∀ r, (x r = -ε ∧ (M r).1 = inner a) ∨
      ∃ (s : Bool) (w : ℝ), 0 ≤ w ∧ w ≤ n*ε-ε ∧ x r = ask δ w s ∧ (M r).1 = outer s

private abbrev word (ε δ : ℝ) (s : Bool) (x : Fin n → ℝ) :=
  push (ask δ (n*ε) s) x

private structure Stage (γ ε δ : ℝ) (p : Policy ℝ (stock k)) (s : Bool)
    (x : Fin n → ℝ) (A : Finset (Slot (stock k))) : Prop where
  pos : 1 ≤ n
  only : ∀ a, mid k a ∉ A
  past : Past ε δ x A
  image : used (run p (word ε δ s x)) = insert (mid k s) (insert (mid k (!s)) A)
  strict : Line.Forced γ (sites δ) p (word ε δ s x)
  lower : 2*(n:ℝ) ≤ cost (sites δ) (word ε δ s x) (run p (word ε δ s x))

private theorem begin_word (h : Regime k γ ε δ) (p : Policy ℝ (stock k))
    (hp : Minimizes γ (sites δ) p) :
    Stage γ ε δ p false (push (-ε) Fin.elim0) ∅ := by
  let x : Fin 1 → ℝ := push (-ε) Fin.elim0
  let l := mid k false
  let r := mid k true
  let y := ask δ ε false
  let v := sites δ
  have b : Bounds ε δ ε := by
    simpa using h.bounds (n := 1) le_rfl (by unfold length; omega)
  have pe := b.pos
  have lo := b.low
  have hi := b.high
  have hn : 1 < (stock k).total := by rw [total,length]; omega
  have e : used (run p (Fin.elim0 : Fin 0 → ℝ)) = ∅ := by simp [used]
  have one := force (x := (Fin.elim0 : Fin 0 → ℝ)) h.gamma hp (by omega) (-ε) l
    (by simp [e]) (fun i ↦ dist (-ε) (v i)) (push l Fin.elim0)
    (by intro i j _; exact Fin.ext (by omega)) (by simp [used])
  have a := one (by
    intro i j
    rw [show i = 0 by omega]
    simp [push,v]) (by
    intro j _ ne
    have z : dist (-ε) (v l.1) < dist (-ε) (v j.1) := by
      change inner false ≠ j.1 at ne
      generalize j.1 = d at *
      fin_cases d <;> norm_num [v,l,sites,mid,inner,Real.dist_eq,abs_eq_max_neg] at * <;> grind
    exact add_lt_add_of_lt_of_le z (mul_le_mul_of_nonneg_left z.le h.gamma))
  have eq := unique (s := false) a.1
  have g : run p x = push l Fin.elim0 := by
    rw [show x = push (-ε) Fin.elim0 from rfl,run_push,eq]
    rfl
  have gx : used (run p x) = {l} := by simp [g,used]
  have rl : r ≠ l := distinct k true
  have two := force (x := x) h.gamma hp hn y r (by simp [gx,rl]) (price ε ε false)
    (push l (push r Fin.elim0)) (by
      rw [inj_push]
      exact ⟨by simp [used,Ne.symm rl],by intro i j _; exact Fin.ext (by omega)⟩)
    (by rw [gx,used_push,used_push]; rw [insert_comm]; simp [used])
    (Fin.forall_fin_succ.mpr ⟨latest b false,Fin.forall_fin_succ.mpr
      ⟨center b false true,fun j ↦ j.elim0⟩⟩)
  have t := two (by
    intro j hj ne
    have nj : j.1 ≠ inner false := fun u ↦ hj (by rw [gx,unique u]; simp [l])
    change inner true ≠ j.1 at ne
    have u : j.1 = outer false ∨ j.1 = outer true := by simp [inner,outer] at *; omega
    rcases u with u|u <;> rw [u] <;>
      norm_num [r,y,mid,inner,outer,ask,price,sites,Real.dist_eq,abs_eq_max_neg] <;>
      (have := h.weight; grind))
  have eq2 := unique (s := true) t.1
  have z : word ε δ false x = push y x := by simp [word,y]
  change Stage γ ε δ p false x ∅
  refine ⟨le_rfl,by simp,?_,?_,?_,?_⟩
  · intro s
    refine ⟨push (mid k s) Fin.elim0,by intro i j _; exact Fin.ext (by omega),by simp [used],?_,?_⟩
    · cases s <;> norm_num [x,cost_push,empty_cost,mid,sites,inner,Real.dist_eq,
        abs_eq_max_neg] <;> grind
    exact Fin.forall_fin_succ.mpr ⟨Or.inl ⟨rfl,rfl⟩,fun j ↦ j.elim0⟩
  · rw [z,run_push,used_push,eq2,gx,insert_comm]
    rfl
  · rw [z]
    exact throughout.mpr ⟨t.2,throughout.mpr ⟨a.2,trivial⟩⟩
  rw [z,run_push,eq2,g,cost_push,cost_push,empty_cost]
  norm_num [x,y,l,mid,inner,sites,ask,Real.dist_eq,abs_eq_max_neg]
  grind

variable {s : Bool} {A : Finset (Slot (stock k))} {p₀ : Policy ℝ (stock k)}

private theorem advance_past (h : Regime k γ ε δ) (G : Stage γ ε δ p₀ s x A)
    (hn : n ≤ length k) (i : Slot (stock k)) (hi : i ∉ A) (eq : i.1 = outer s) :
    Past ε δ (word ε δ s x) (insert i A) := by
  intro a
  obtain ⟨M,hm,u,d,w⟩ := G.past a
  have hv := h.bounds G.pos hn
  have g := (across hv s).2.2.2.1
  refine ⟨push i M,inj_push.mpr ⟨?_,hm⟩,?_,?_,?_⟩
  · rw [u,mem_insert,not_or]
    exact ⟨not_mid eq a,hi⟩
  · rw [used_push,u,insert_comm]
  · rw [word,cost_push,eq,Nat.cast_succ]
    linarith only [d,g]
  rw [Fin.forall_fin_succ]
  constructor
  · exact Or.inr ⟨s,n*ε,mul_nonneg (by positivity) h.pos.le,
      by rw [Nat.cast_succ]; linarith,rfl,eq⟩
  intro r
  simp only [word,push,Fin.cons_succ]
  rcases w r with e|⟨a,t,ht,he,ux,um⟩
  · exact Or.inl e
  exact Or.inr ⟨a,t,ht,by rw [Nat.cast_succ]; linarith [h.pos],ux,um⟩

private theorem candidate (h : Regime k γ ε δ) (l : 1 ≤ n)
    (only : ∀ a, mid k a ∉ A) (past : Past ε δ x A)
    (hn : n+1 ≤ length k) :
    ∃ a : Fin (n+1) → Slot (stock k), Injective a ∧
      used a = insert (mid k s) (insert (mid k (!s)) A) ∧
      cost (sites δ) (word ε δ s x) a ≤ 1+ε+n*(2*δ) ∧
      ∀ r, tight (sites δ) (price ε (n*ε) s) (word ε δ s x r) (a r).1 := by
  obtain ⟨M,hm,u,d,w⟩ := past (!s)
  have hv := h.bounds l (by omega)
  refine ⟨push (mid k s) M,inj_push.mpr ⟨?_,hm⟩,?_,?_,?_⟩
  · rw [u,mem_insert,not_or]
    exact ⟨distinct k s,only _⟩
  · rw [used_push,u]
  · rw [word,cost_push]
    change dist _ (sites δ (inner s)) + _ ≤ _
    linarith only [d,(across hv s).2.2.1]
  rw [Fin.forall_fin_succ]
  refine ⟨latest hv s,fun r ↦ ?_⟩
  simp only [word,push,Fin.cons_succ]
  rcases w r with ⟨u,e⟩|⟨a,t,ht,he,ux,um⟩
  · rw [u,e]
    exact center hv _ _
  rw [ux,um]
  exact older hv _ _ ht he

private theorem step (h : Regime k γ ε δ) (hp : Minimizes γ (sites δ) p₀)
    (G : Stage γ ε δ p₀ s x A) (hn : n+2 ≤ length k) (room : 0 < (vacant A s).card) :
    ∃ B, Stage γ ε δ p₀ (!s) (word ε δ s x) B ∧
      (vacant B s).card + 1 = (vacant A s).card ∧ vacant B (!s) = vacant A (!s) := by
  let z := word ε δ s x
  let u := ((n+1:ℕ):ℝ)*ε
  let y := ask δ u (!s)
  let i := p₀ (n+1) z (run p₀ z) y
  have hl : n+1 < (stock k).total := by rw [total]; omega
  have hv : Bounds ε δ u := h.bounds (by omega) (by omega)
  have g : ∀ (j : Slot (stock k)), j.1 = outer s → j ∉ A →
      (∀ t, mid k t ∉ insert j A) ∧ Past ε δ z (insert j A) := by
    intro j e hj
    exact ⟨fun t ↦ by rw [mem_insert,not_or]; exact ⟨(not_mid e t).symm,G.only _⟩,
      advance_past h G (by omega) j hj e⟩
  obtain ⟨j,hj⟩ := card_pos.mp room
  obtain ⟨w,hj⟩ := mem_sdiff.mp hj
  have ej := (mem_filter.mp w).2
  have fj : j ∉ used (run p₀ z) := by
    rw [G.image,mem_insert,not_or,mem_insert,not_or]
    exact ⟨not_mid ej _,not_mid ej _,hj⟩
  obtain ⟨d,past⟩ := g j ej hj
  obtain ⟨M,hm,e,_,good⟩ := candidate (s := !s) h (by omega) d past hn
  have em : used M = insert j (used (run p₀ z)) := by
    rw [e,G.image,Bool.not_not]
    ext
    simp only [mem_insert]
    tauto
  have a := across hv (!s)
  rw [Bool.not_not] at a
  obtain ⟨lo,up,_,_,gap⟩ := a
  have win := force h.gamma hp hl y j fj (price ε u (!s)) M hm em good (by
    intro t ht ne
    rw [G.image] at ht
    have et := (free ht).resolve_left (by rwa [ej,ne_comm] at ne)
    rw [ej,et]
    have m := mul_le_mul_of_nonneg_left gap h.gamma
    change dist y (sites δ (outer s)) < 4 at up
    linarith only [up,m,h.weight,dist_nonneg (x := y) (y := sites δ (outer (!s)))])
  have ei : i.1 = outer s := win.1.trans ej
  have fi := (hp z hl y).1
  rw [G.image,mem_insert,not_or,mem_insert,not_or] at fi
  have ia : i ∉ A := fi.2.2
  obtain ⟨di,pi⟩ := g i ei ia
  refine ⟨insert i A,⟨by omega,di,pi,?_,?_,?_⟩,?_,?_⟩
  · rw [word,run_push,used_push,G.image,Bool.not_not]
    change insert i _ = _
    ext
    simp only [mem_insert]
    tauto
  · exact throughout.mpr ⟨win.2,G.strict⟩
  · rw [word,run_push,cost_push]
    change 2 * ((n+1:ℕ):ℝ) ≤ dist y (sites δ i.1) + cost _ z (run p₀ z)
    rw [ei,Nat.cast_succ]
    change 2 ≤ dist y (sites δ (outer s)) at lo
    have l : 2*(n:ℝ) ≤ cost (sites δ) z (run p₀ z) := G.lower
    linarith only [l,lo]
  · have eq : vacant (insert i A) s = (vacant A s).erase i := by
      ext
      simp [vacant]
      tauto
    rw [eq]
    exact card_erase_add_one (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ei⟩,ia⟩)
  have ne : i.1 ≠ outer (!s) := by rw [ei]; cases s <;> decide
  ext t
  by_cases e : t = i
  · simp [e,vacant,ne]
  simp [vacant,e]

private theorem rounds (h : Regime k γ ε δ)
    (t : ℕ) (ht : t ≤ k+1) :
    ∃ x : Fin (2*t+1) → ℝ, ∀ p₀ : Policy ℝ (stock k), Minimizes γ (sites δ) p₀ →
    ∃ A : Finset (Slot (stock k)),
      Stage γ ε δ p₀ false x A ∧
      (vacant A false).card + t = k+1 ∧ (vacant A true).card + t = k+1 := by
  induction t with
  | zero =>
    rw [Nat.mul_zero]
    exact ⟨push (-ε) Fin.elim0, fun p₀ hp ↦
      ⟨∅,begin_word h p₀ hp,empty_vacant _ _,empty_vacant _ _⟩⟩
  | succ t ih =>
    obtain ⟨x,ihx⟩ := ih (by omega)
    rw [show 2*(t+1)+1 = 2*t+1+1+1 by omega]
    refine ⟨word ε δ true (word ε δ false x), fun p₀ hp ↦ ?_⟩
    obtain ⟨A,G,l,r⟩ := ihx p₀ hp
    obtain ⟨B,H,u,v⟩ := step h hp G (by unfold length; omega) (by omega)
    have vv : vacant B true = vacant A true := v
    obtain ⟨C,K,a,b⟩ := step h hp H (by unfold length; omega) (by
      change 0 < (vacant B true).card
      rw [vv]
      omega)
    change (vacant C true).card + 1 = (vacant B true).card at a
    change vacant C false = vacant B false at b
    exact ⟨C,K,by rw [b]; omega,by rw [vv] at a; omega⟩

private theorem full {a : Fin n → Slot (stock k)} (hn : n = length k)
    (ha : Injective a) : support a = univ := by
  have e : used a = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [used_card ha,card_univ,card_slot,total,hn])
  rw [support,e]
  exact eq_univ_of_forall fun j ↦ mem_image.mpr
    ⟨⟨j,⟨0,(stock k).pos _⟩⟩,mem_univ _,rfl⟩

/-- Positive optimum with all sites used, and strict decisions between sites. -/
def Loss (γ δ R : ℝ) (x : Fin (length k) → ℝ) (p : Policy ℝ (stock k)) :=
  Line.Forced γ (sites δ) p x ∧
    (∃ a : Fin (length k) → Slot (stock k), Optimal (sites δ) x a) ∧
    ∀ a : Fin (length k) → Slot (stock k), Optimal (sites δ) x a →
      support a = univ ∧ 0 < cost (sites δ) x a ∧
      R * cost (sites δ) x a < cost (sites δ) x (run p x)

/-- Every minimizing policy follows the example, including arbitrary label ties. -/
theorem finite_loss (h : Regime k γ ε δ) :
    ∃ x, ∀ p₀ : Policy ℝ (stock k), Minimizes γ (sites δ) p₀ →
      Loss γ δ (length k - 1 : ℝ) x p₀ := by
  obtain ⟨x,H⟩ := rounds h (k+1) le_rfl
  have z : length k = 2*(k+1)+1+1 := by unfold length; omega
  unfold Loss
  rw [z]
  let y := word ε δ false x
  refine ⟨y,fun p₀ hp ↦ ?_⟩
  obtain ⟨A,G,_⟩ := H p₀ hp
  obtain ⟨M,hm,_,u,_⟩ := candidate (s := false) h G.pos G.only G.past z.ge
  have hn := room hm
  refine ⟨G.strict,exists_optimal _ _ _ hn,fun a ha ↦ ⟨full z.symm ha.1,?_⟩⟩
  have t := h.bounds G.pos (by omega)
  have high : cost (sites δ) y a < 2 := by
    apply lt_of_le_of_lt (ha.2 M hm) (u.trans_lt _)
    have b := h.budget
    rw [z,Nat.cast_succ] at b
    linarith only [b,t.low,t.first,h.pos]
  have l : 2 * ((2*(k+1)+1:ℕ):ℝ) ≤ cost (sites δ) y (run p₀ y) := G.lower
  have q : (1:ℝ) ≤ ((2*(k+1)+1:ℕ):ℝ) := by exact_mod_cast G.pos
  have e : ε ≤ 1/8 := by linarith [t.first,t.low,t.high,h.pos]
  have hg : 1 ≤ γ := by nlinarith [h.weight,h.gamma]
  constructor
  · by_contra! w
    have eq := scaled hg hp hn ha
    rw [le_antisymm w cost_nonneg,mul_zero] at eq
    linarith only [l,q,eq]
  rw [Nat.cast_succ,add_sub_cancel_right]
  exact (mul_lt_mul_of_pos_left high (by linarith)).trans_le (by rwa [mul_comm])

private theorem parameters (h : 40 * (length k : ℝ)^2 ≤ γ) :
    ∃ ε δ, Regime k γ ε δ ∧ Injective (sites δ) := by
  let N : ℝ := length k
  have pn : 0 < N := by unfold N length; positivity
  have pg : 0 < γ := (show 0 < 40 * N^2 by positivity).trans_le h
  have pd : 0 < 5 * N * (2/γ) := by positivity
  refine ⟨2/γ,5*N*(2/γ),⟨by positivity,by field_simp,?_,?_⟩,?_⟩
  · change 2*N*(2/γ) ≤ _
    linarith
  · change N*(5*N*(2/γ)) ≤ 1/4
    field_simp
    linarith only [show 40*N^2 ≤ γ from h]
  generalize 5*N*(2/γ) = d at pd ⊢
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [sites] <;> grind

/-- A common word defeats every minimizing policy at this supply and scale. -/
def ForcedLoss (k : ℕ) (γ δ R : ℝ) :=
  ∃ x, ∀ p : Policy ℝ (stock k), Minimizes γ (sites δ) p → Loss γ δ R x p

/-- Every sufficiently large finite weight permits a loss exceeding √(γ/40)/2.
The number of slots is chosen together with the weight. -/
theorem growth (h : 640 ≤ γ) :
    ∃ k δ, Injective (sites δ) ∧ 40 * (length k : ℝ)^2 ≤ γ ∧
      ForcedLoss k γ δ (Real.sqrt (γ/40)/2) := by
  let t := Real.sqrt (γ/40)
  have sq : t^2 = γ/40 := Real.sq_sqrt (by linarith)
  have lo : 4 ≤ t := by nlinarith [show 0 ≤ t from Real.sqrt_nonneg _]
  let j := ⌊t/2⌋₊
  have a : (j:ℝ) ≤ t/2 := Nat.floor_le (by linarith)
  have b : t/2 < (j:ℝ) + 1 := Nat.lt_floor_add_one _
  have lj : 2 ≤ j := by
    exact Nat.le_floor (by push_cast; linarith)
  let k := j - 2
  have eq : (length k : ℝ) = 2 * (j:ℝ) := by
    exact_mod_cast (show length k = 2*j by unfold length k; omega)
  have big : 40 * (length k : ℝ)^2 ≤ γ := by
    nlinarith [show 0 ≤ (length k:ℝ) by positivity]
  obtain ⟨ε,δ,G,hi⟩ := parameters big
  obtain ⟨x,H⟩ := finite_loss G
  refine ⟨k,δ,hi,big,x,fun p hp ↦ ?_⟩
  obtain ⟨u,v,w⟩ := H p hp
  refine ⟨u,v,fun f hf ↦ ?_⟩
  obtain ⟨s,pos,e⟩ := w f hf
  refine ⟨s,pos,lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ pos.le) e⟩
  change t/2 ≤ _
  linarith [show (2:ℝ) ≤ j by exact_mod_cast lj]

/-- No constant works uniformly in the weight and capacities even with four sites. -/
theorem unbounded (R : ℝ) :
    ∃ γ k δ, 1 < γ ∧ Injective (sites δ) ∧
      ForcedLoss k γ δ R := by
  obtain ⟨k,hk⟩ := exists_nat_gt R
  let g := 40 * (length k : ℝ)^2
  obtain ⟨ε,δ,h,hi⟩ := parameters (k := k) (γ := g) le_rfl
  obtain ⟨x,H⟩ := finite_loss h
  refine ⟨g,k,δ,?_,hi,x,fun p hp ↦ ?_⟩
  · unfold g length
    push_cast
    nlinarith
  obtain ⟨u,v,w⟩ := H p hp
  refine ⟨u,v,fun f hf ↦ ?_⟩
  obtain ⟨s,pos,e⟩ := w f hf
  refine ⟨s,pos,lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ pos.le) e⟩
  unfold length
  push_cast
  linarith

end OnlineTransportation.WFA.Four
