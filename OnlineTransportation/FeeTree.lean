module

public import OnlineTransportation.Directed
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Opening fees on a finite tree

Use the shrinking edge lengths and growing batches of Fotakis's facility-location
lower bound. Here the choice of child is deterministic once the policy is fixed.
Each site can hold the entire word, including after an early stop.
`obstruction` treats every optimum. `no_bound` rules out every support-only rate.
-/

@[expose] public section
noncomputable section
namespace OnlineTransportation.WFA.FeeTree
open Function Finset Priced
open scoped Classical

variable {H n : ℕ} {f : ℝ}

/-- Paths stored with the newest branch first. -/
abbrev Node (H : ℕ) := Σ i : Fin (H+1), List.Vector (Fin H) i.val

/-- Number of sites, including internal vertices. -/
abbrev count (H : ℕ) := Fintype.card (Node H)

/-- One site per vertex. -/
def site (H : ℕ) : Fin (count H) ≃ Node H := (Fintype.equivFin _).symm

/-- Through the phase just before depth i. -/
def volume (H i : ℕ) := ∑ j ∈ range i, (H+1)^j

/-- Branch labels from the vertex back to the root. -/
def path (x : Node H) := x.2.val

/-- Membership in the subtree rooted at v. -/
def inside (v x : Node H) := path v <:+ path x

/-- Length of the incoming edge. The root cut never separates two vertices. -/
def edgeCost (f : ℝ) (v : Node H) := f / ((H:ℝ)+1)^v.1.val

/-- The contribution from one subtree boundary. -/
def cut (f : ℝ) (v x y : Node H) :=
  if inside v x ↔ inside v y then 0 else edgeCost f v

/-- Each edge is paid once exactly when it separates the two endpoints. -/
def travel (f : ℝ) (x y : Node H) := ∑ v, cut f v x y

/-- Count all levels, including the root. -/
theorem size (H : ℕ) : count H = (∑ i : Fin (H+1), H^i.val) ∧
    count H * H + 1 = H^(H+1) + count H := by
  have h : count H = ∑ i : Fin (H+1), H^i.val := by simp [count,Node]
  refine ⟨h,?_⟩
  rw [h,Fin.sum_univ_eq_sum_range (fun i ↦ H^i),mul_comm,← geom_sum_succ,
    sum_range_succ (fun i ↦ H^i) (H+1),add_comm]

theorem path_inj : Injective (path (H := H)) := by
  rintro ⟨⟨i,hi⟩,⟨x,hx⟩⟩ ⟨⟨j,hj⟩,⟨y,hy⟩⟩ (e : x = y)
  subst y
  change x.length = i at hx
  change x.length = j at hy
  subst i j
  rfl

theorem edge_pos (hf : 0 < f) (x : Node H) : 0 < edgeCost f x := by
  unfold edgeCost
  positivity

theorem nonneg (hf : 0 < f) (v x y : Node H) : 0 ≤ cut f v x y := by
  unfold cut
  split
  · exact le_rfl
  exact (edge_pos hf v).le

theorem outside (hf : 0 < f) {x y : Node H} (h : ¬inside x y) :
    edgeCost f x ≤ travel f x y := by
  apply le_trans _ (single_le_sum (s := univ) (fun v _ ↦ nonneg hf v x y) (mem_univ x))
  simp [cut,h,show inside x x from List.suffix_refl _]

theorem symm (f : ℝ) (x y : Node H) : travel f x y = travel f y x := by
  apply sum_congr rfl
  intro v _
  simp only [cut,iff_comm (a := inside v x)]

/-- The cut sum is a metric, with reversal constant one. -/
def tree (H : ℕ) (hf : 0 < f) : Directed (Node H) 1 where
  cost := travel f
  one := le_rfl
  pos x y := sum_nonneg fun v _ ↦ nonneg hf v x y
  self x := by simp [travel,cut]
  sep x y h := by
    by_cases a : inside x y
    · have b : ¬inside y x := fun b ↦ h (path_inj
        (List.IsSuffix.eq_of_length_le a (List.IsSuffix.length_le b)))
      rw [symm]
      exact (edge_pos hf y).trans_le (outside hf b)
    exact (edge_pos hf x).trans_le (outside hf a)
  tri x y z := by
    unfold travel
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have := edge_pos hf v
    unfold cut
    split_ifs <;> first | linarith | tauto
  rev x y := by rw [one_mul,symm]

private def child (x : Node H) (hx : x.1.val < H) (i : Fin H) : Node H :=
  ⟨⟨x.1.val+1,Nat.succ_lt_succ hx⟩,⟨i :: path x,congrArg Nat.succ x.2.property⟩⟩

private theorem child_edge (x : Node H) (hx : x.1.val < H) (i : Fin H) :
    travel f x (child x hx i) = edgeCost f (child x hx i) := by
  let y := child x hx i
  have h : path y = i :: path x := rfl
  have xy : inside x y := ⟨[i],rfl⟩
  have ne : ¬inside y x := by
    intro e
    have u := List.IsSuffix.length_le e
    rw [h,List.length_cons] at u
    omega
  unfold travel
  rw [sum_eq_single y]
  · change cut f y x y = _
    simp [cut,ne,show inside y y from List.suffix_refl _,y]
  · intro v _ hv
    apply ite_eq_left
    constructor
    · exact fun e ↦ List.IsSuffix.trans e xy
    intro e
    apply List.suffix_of_suffix_length_le e xy
    have a := List.IsSuffix.length_le e
    have b : (path v).length ≠ (path y).length :=
      fun q ↦ hv (path_inj (List.IsSuffix.eq_of_length e q))
    rw [h,List.length_cons] at a b
    omega
  simp

private theorem unused_child (x : Node H) (hx : x.1.val < H)
    (S : Finset (Fin (count H))) (hs : S.card < H) :
    ∃ i, ∀ j ∈ S, ¬inside (child x hx i) (site H j) := by
  by_contra! bad
  choose j hj h using bad
  have inj : Injective j := by
    intro a b e
    have u := h a
    rw [e] at u
    have eq := (List.suffix_of_suffix_length_le u (h b) (by simp [path,child])).eq_of_length
      (by simp [path,child])
    exact (List.cons.inj eq).1
  have le := card_le_card (show univ.image j ⊆ S from by
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact hj a)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at le
  exact hs.not_ge le

variable {c : Supply (count H)} {x : Fin n → Node H}

/-- Equal fees at all vertices. -/
def fees (H : ℕ) (hf : 0 < f) : Fees (count H) := ⟨fun _ ↦ f, fun _ ↦ hf.le⟩

/-- Cost of serving the word at v before opening it. -/
def drag (x : Fin n → Node H) (v : Node H) (f : ℝ) := ∑ r, travel f (x r) v

/-- Full bill with zero marginal charges. -/
def price (hf : 0 < f) (x : Fin n → Node H) (a : Fin n → Slot c) :=
  totalBill (arcs (tree H hf) (site H) (freeCopies c)) (fees H hf) x a

private def trips (f : ℝ) (x : Fin n → Node H) (a : Fin n → Slot c) :=
  ∑ r, travel f (x r) (site H (a r).1)

private theorem formula (hf : 0 < f) (a : Fin n → Slot c) :
    price hf x a = trips f x a + (support a).card * f := by
  unfold price totalBill
  rw [free_bill _ (fun _ ↦ rfl)]
  simp [paid,fees,trips,arcs,tree]

private theorem charge_le (hf : 0 < f) (a : Fin n → Slot c) :
    (support a).card * f ≤ price hf x a := by
  rw [formula]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ (tree H hf).pos _ _)

private theorem phase (hf : 0 < f) (p : Policy (Node H) c) (x : Fin n → Node H)
    (v : Node H) (fresh : ∀ j ∈ support (run p x), ¬inside v (site H j)) (t : ℕ) :
    ∃ y : Fin (n+t) → Node H, drag y v f = drag x v f ∧
      trips f x (run p x) ≤ trips f y (run p y) ∧
      (support (run p x) ⊂ support (run p y) ∨
        (support (run p y) = support (run p x) ∧
        trips f x (run p x) + t * edgeCost f v ≤ trips f y (run p y))) := by
  induction t with
  | zero => exact ⟨x,rfl,le_rfl,Or.inr ⟨rfl,by simp⟩⟩
  | succ t ih =>
    obtain ⟨y,d,u,h⟩ := ih
    let i := p _ y (run p y) v
    have e : trips f (push v y) (run p (push v y)) =
        travel f v (site H i.1) + trips f y (run p y) := by
      rw [run_push,trips,Fin.sum_univ_succ]
      simp [push,i,trips]
    have s : support (run p (push v y)) = insert i.1 (support (run p y)) := by
      rw [run_push,support_push]
    refine ⟨push v y,?_,?_,?_⟩
    · change drag (push v y) v f = _
      rw [← d,drag,Fin.sum_univ_succ]
      simp [push,drag,show travel f v v = 0 from (tree H hf).self v]
    · rw [e]
      exact u.trans (le_add_of_nonneg_left ((tree H hf).pos _ _))
    rw [s,e]
    rcases h with h|⟨h,g⟩
    · exact Or.inl (h.trans_subset (subset_insert _ _))
    rw [h]
    by_cases hi : i.1 ∈ support (run p x)
    · refine Or.inr ⟨insert_eq_of_mem hi,?_⟩
      rw [Nat.cast_succ]
      linarith only [g,outside hf (fresh i.1 hi)]
    exact Or.inl (ssubset_insert hi)

private theorem batch (hf : 0 < f) (p : Policy (Node H) c) (x : Fin n → Node H)
    (v : Node H) (fresh : ∀ j ∈ support (run p x), ¬inside v (site H j)) :
    ∃ y : Fin (n+(H+1)^v.1.val) → Node H, drag y v f = drag x v f ∧
      price hf x (run p x) + f ≤ price hf y (run p y) := by
  obtain ⟨y,d,u,h⟩ := phase hf p x v fresh ((H+1)^v.1.val)
  refine ⟨y,d,?_⟩
  rw [formula,formula]
  rcases h with h|⟨h,g⟩
  · have a : ((support (run p x)).card : ℝ) + 1 ≤ (support (run p y)).card :=
      by exact_mod_cast card_lt_card h
    linarith only [u,mul_le_mul_of_nonneg_right a hf.le]
  rw [h]
  unfold edgeCost at g
  push_cast at g
  rw [mul_div_cancel₀ _ (by positivity)] at g
  linarith only [g]

private theorem advance (hf : 0 < f) (v : Node H) (hv : v.1.val < H)
    (i : Fin H) (x : Fin (volume H (v.1.val+1)) → Node H) :
    drag x (child v hv i) f * H < drag x v f * H + f := by
  have u : drag x (child v hv i) f ≤ drag x v f +
      volume H (v.1.val+1) * edgeCost f (child v hv i) := by
    have d := sum_le_sum (s := univ) fun r _ ↦
      (tree H hf).tri (x r) v (child v hv i)
    change (∑ r, travel f (x r) (child v hv i)) ≤
      ∑ r, (travel f (x r) v + travel f v (child v hv i)) at d
    simpa only [sum_add_distrib,child_edge,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,drag] using d
  have e : (volume H (v.1.val+1) : ℝ) * H + 1 = ((H:ℝ)+1)^(v.1.val+1) := by
    exact_mod_cast geom_sum_mul_add H (v.1.val+1)
  have w : edgeCost f (child v hv i) * ((H:ℝ)+1)^(v.1.val+1) = f :=
    div_mul_cancel₀ _ (by positivity)
  have g := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) H)
  rw [← e] at w
  linarith only [w,g,edge_pos hf (child v hv i)]

private theorem step_volume (H i : ℕ) :
    volume H (i+1) = volume H i + (H+1)^i := sum_range_succ _ _

/-- Stop when fees suffice. Otherwise the next untouched branch pays a full fee. -/
private theorem descend (hf : 0 < f) (p : Policy (Node H) c) (k : ℕ) (hk : k ≤ H) :
    ∃ (v : Node H) (x : Fin (volume H (v.1.val+1)) → Node H),
      (drag x v f * H < v.1.val * f ∨ drag x v f = 0) ∧
      (H * f ≤ price hf x (run p x) ∨
        (v.1.val = k ∧ (k+1 : ℝ) * f ≤ price hf x (run p x))) := by
  induction k with
  | zero =>
    let v : Node H := ⟨⟨0,Nat.succ_pos _⟩,⟨[],rfl⟩⟩
    let x : Fin 0 → Node H := Fin.elim0
    obtain ⟨y,d,h⟩ := batch hf p x v (by simp [support,used])
    have e : volume H (v.1.val+1) = 0 + (H+1)^v.1.val := by simp [v,volume]
    refine ⟨v,?_⟩
    rw [e]
    refine ⟨y,Or.inr (d.trans (by simp [drag])),Or.inr ⟨rfl,?_⟩⟩
    simpa [formula,trips,support,used] using h
  | succ k ih =>
    obtain ⟨v,x,d,h⟩ := ih (by omega)
    rcases h with h|⟨e,h⟩
    · exact ⟨v,x,d,Or.inl h⟩
    by_cases hs : (support (run p x)).card < H
    · have hv : v.1.val < H := by omega
      obtain ⟨i,hi⟩ := unused_child v hv _ hs
      let w := child v hv i
      obtain ⟨y,dy,hy⟩ := batch hf p x w hi
      refine ⟨w,?_⟩
      rw [show volume H (w.1.val+1) = volume H (v.1.val+1)+(H+1)^w.1.val from
        step_volume H w.1.val]
      refine ⟨y,Or.inl ?_,Or.inr ⟨congrArg Nat.succ e,?_⟩⟩
      · rw [dy,show w.1.val = v.1.val+1 from rfl,Nat.cast_succ]
        have b : drag x v f * H ≤ v.1.val * f :=
          d.elim LT.lt.le fun g ↦ by rw [g,zero_mul]; positivity
        exact (advance hf v hv i x).trans_le (by linarith only [b])
      rw [Nat.cast_succ]
      linarith only [h,hy]
    have s : (H:ℝ) ≤ (support (run p x)).card := by exact_mod_cast le_of_not_gt hs
    exact ⟨v,x,d,Or.inl ((mul_le_mul_of_nonneg_right s hf.le).trans (charge_le hf _))⟩

private theorem single (hf : 0 < f) (v : Node H) (x : Fin n → Node H) (hn : 0 < n)
    (hc : ∀ j, n ≤ c.cap j) :
    ∃ a : Fin n → Slot c, Injective a ∧ price hf x a = drag x v f + f := by
  let j := (site H).symm v
  let a : Fin n → Slot c := fun r ↦ ⟨j,Fin.castLE (hc j) r⟩
  have ha : Injective a := by
    intro r s e
    exact Fin.ext (congrArg (fun i : Slot c ↦ i.2.val) e)
  have h : support a = {j} := by
    have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    simp [support,used,a,image_image,Function.comp_def,image_const]
  refine ⟨a,ha,?_⟩
  rw [formula,h]
  simp [trips,a,j,drag]

/-- Offline optimality with opening fees and unrestricted slot image. -/
def Cheapest (hf : 0 < f) (x : Fin n → Node H) (a : Fin n → Slot c) :=
  Injective a ∧ ∀ b : Fin n → Slot c, Injective b → price hf x a ≤ price hf x b

/-- The tree and charges are fixed before the policy. At the resulting stopping
time every optimum opens exactly one facility and pays less than two fees in all. -/
theorem obstruction (hH : 2 ≤ H) (hf : 0 < f) (hc : ∀ j, volume H (H+1) ≤ c.cap j)
    (p : Policy (Node H) c) (hp : Legal p) :
    ∃ (n : ℕ) (x : Fin n → Node H), 0 < n ∧ n ≤ volume H (H+1) ∧ n ≤ c.total ∧
      Injective (run p x) ∧ H * f ≤ price hf x (run p x) ∧
      (∃ a : Fin n → Slot c, Cheapest hf x a) ∧
      ∀ a : Fin n → Slot c, Cheapest hf x a →
        (support a).card = 1 ∧ f ≤ price hf x a ∧ price hf x a < 2*f ∧
        (H:ℝ)/2 * price hf x a < price hf x (run p x) := by
  obtain ⟨v,x,d,h⟩ := descend hf p H le_rfl
  have hi : v.1.val ≤ H := Nat.le_of_lt_succ v.1.isLt
  have hu : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hd : drag x v f < f := by
    rcases d with d|d
    · apply lt_of_mul_lt_mul_right _ hu.le
      have b : (v.1.val : ℝ) ≤ H := by exact_mod_cast hi
      exact d.trans_le ((mul_le_mul_of_nonneg_right b hf.le).trans_eq (mul_comm _ _))
    rwa [d]
  have hl : H * f ≤ price hf x (run p x) := by
    rcases h with h|⟨_,h⟩
    · exact h
    linarith
  have hn : 0 < volume H (v.1.val+1) := by
    rw [step_volume]
    positivity
  have hv : volume H (v.1.val+1) ≤ volume H (H+1) :=
    sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hi))
  obtain ⟨b,hb,e⟩ := single hf v x hn (c := c) fun j ↦ hv.trans (hc j)
  have ht := room hb
  refine ⟨_,x,hn,hv,ht,hp x ht,hl,total_optimal _ _ x ht,?_⟩
  intro a ha
  have u : price hf x a < 2*f := (ha.2 b hb).trans_lt (by rw [e]; linarith)
  have w : 0 < (support a).card := card_pos.mpr
    ⟨_,mem_image.mpr ⟨_,mem_used.mpr ⟨⟨0,hn⟩,rfl⟩,rfl⟩⟩
  have l := charge_le hf (x := x) a
  have s : (support a).card < 2 := by
    exact_mod_cast (lt_of_mul_lt_mul_right (l.trans_lt u) hf.le)
  have g : (support a).card = 1 := by omega
  rw [g,Nat.cast_one,one_mul] at l
  exact ⟨g,l,u,by linarith only [hl,mul_lt_mul_of_pos_left u hu]⟩

/-- A common finite supply and the nonempty prefixes witnessing failure.
The optimum price interval is uniform over policies and minimizing assignments. -/
structure Counterexample (hf : 0 < f) (g : ℕ → ℝ) (H : ℕ) (c : Supply (count H)) : Prop where
  height : 2 ≤ H
  stock : ∀ j, c.cap j = volume H (H+1)
  defeat : ∀ p : Policy (Node H) c, Legal p →
    ∃ (n : ℕ) (x : Fin n → Node H), 0 < n ∧ n ≤ volume H (H+1) ∧ n ≤ c.total ∧
      (∃ a : Fin n → Slot c, Cheapest hf x a) ∧
      ∀ a : Fin n → Slot c, Cheapest hf x a →
        (support a).card = 1 ∧ f ≤ price hf x a ∧ price hf x a < 2*f ∧
        g (support a).card * price hf x a < price hf x (run p x)

/-- No real-valued function of optimum support bounds the best achievable factor,
even with fixed equal positive fees. -/
theorem no_bound (hf : 0 < f) (g : ℕ → ℝ) :
    ∃ (H : ℕ) (c : Supply (count H)), Counterexample hf g H c := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * g 1)
  let H := k+2
  let c : Supply (count H) := ⟨fun _ ↦ volume H (H+1),fun _ ↦ by rw [step_volume]; positivity⟩
  have h : 2 ≤ H := Nat.le_add_left _ _
  refine ⟨H,c,h,fun _ ↦ rfl,fun p hp ↦ ?_⟩
  obtain ⟨n,x,r,u,ht,_,_,a,b⟩ := obstruction h hf (fun _ ↦ le_rfl) p hp
  refine ⟨n,x,r,u,ht,a,fun u hu ↦ ?_⟩
  obtain ⟨s,l,z,t⟩ := b u hu
  refine ⟨s,l,z,?_⟩
  rw [s]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by unfold H; push_cast; linarith)
    (hf.le.trans l)) t

end OnlineTransportation.WFA.FeeTree
