import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H1.R1.H4: hypothesis H4 of reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H1.R1
-- Credit: @yuanli19960805

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46e6f78ce7e4e821fb07e1008cf0906122191c07/proofs/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H2.lean (via LTS Wiki)
-- The general peeling checker below is adapted from the merged sibling proof.
-- The graph masks, neighbourhood trees, level maps and embeddings for the
-- present eight-vertex template are generated anew.
/-! Kernel-checked certificates: every triangle-free graph `C` on `N` vertices contains the
template `G` (given by a non-edge mask `pat`) in its complement.

Invariant `GoodP k R`: whenever `l` labels a `k`-element set `P` of `C` that occurs in a
minimum-degree peeling of `C` (`Peel`), and every edge of `C` between labelled vertices lies in
the relation `R`, the template embeds. Level `k` lists host graphs `h` with `GoodP k (hb h)`.
A level is proved from the next one by adding the vertex peeled last from the next set: its
neighbourhood `S` among the labelled vertices is covered by boxes `lo ⊆ S ⊆ hi`, read from a
bit stream. Leaves: an explicit embedding of `G` into the complement of the box graph; a
permutation sending the box graph into a host of the next level; or a degree contradiction (the
added vertex has minimum degree in the next set, so its degree is at most that of any labelled
vertex). Splits branch on a vertex the kernel recomputes. -/

namespace OMA.E1182SecondEight
open SimpleGraph Finset

/-- carrier of a kernel-decided fact: definitions are checked one after another -/
structure Holds (p : Prop) : Type where
  out : p

/-! ## Bits -/

def tb (m i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

theorem tb_eq (m i : Nat) : tb m i = m.testBit i := by
  have h : tb m i = Nat.beq ((m >>> i) &&& 1) 1 := rfl
  rw [h, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m >>> i) with e | e <;> rw [e] <;> rfl

theorem tb_or_shl (a v j : Nat) :
    tb (Nat.lor a (Nat.shiftLeft 1 v)) j = (tb a j || decide (v = j)) := by
  have h : Nat.lor a (Nat.shiftLeft 1 v) = a ||| 1 <<< v := rfl
  rw [h, tb_eq, tb_eq, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

theorem tb_xor_shl (a v j : Nat) :
    tb (Nat.xor a (Nat.shiftLeft 1 v)) j = (tb a j != decide (v = j)) := by
  have h : Nat.xor a (Nat.shiftLeft 1 v) = a ^^^ 1 <<< v := rfl
  rw [h, tb_eq, tb_eq, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

/-- adjacency of a host: row `i` occupies bits `16 i .. 16 i + 15` -/
def hb (h i j : Nat) : Bool := tb h (Nat.add (Nat.mul 16 i) j)
/-- a 4-bit digit read at bit offset `s` -/
def digs (w s : Nat) : Nat := Nat.land (Nat.shiftRight w s) 15
def dig (w i : Nat) : Nat := digs w (Nat.mul 4 i)

def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | m+1, p => p m && allLt m p

theorem allLt_spec {p : Nat → Bool} : ∀ {m : Nat}, allLt m p = true → ∀ i, i < m → p i = true := by
  intro m
  induction m with
  | zero => intro _ i hi; omega
  | succ m ih =>
    intro h i hi
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact ih h.2 i h'
    · exact h.1

def cntLt (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => Nat.add (cntLt p m) (cond (p m) 1 0)

theorem cntLt_range (p : Nat → Bool) : ∀ m : Nat,
    ((range m).filter (fun j => p j = true)).card = cntLt p m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.range_add_one, filter_insert]
    have hn : m ∉ (range m).filter (fun j => p j = true) := by simp
    show _ = cntLt p m + cond (p m) 1 0
    cases hp : p m
    · simp only [Bool.false_eq_true, if_false, cond_false, ih]; rfl
    · rw [if_pos rfl, card_insert_of_notMem hn, ih]; rfl

theorem cntLt_card (p : Nat → Bool) (m : Nat) :
    (univ.filter (fun j : Fin m => p j.val = true)).card = cntLt p m := by
  rw [← Finset.card_map Fin.valEmbedding, ← cntLt_range]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, hj⟩
  · rintro ⟨hx, hp⟩; exact ⟨⟨x, hx⟩, hp, rfl⟩

/-! ## The template -/

def Found (n pat : Nat) {N : Nat} (C : SimpleGraph (Fin N)) : Prop :=
  ∃ g : Fin n ↪ Fin N, ∀ i j : Fin n, i < j → pat.testBit (i.val*n+j.val) = false →
    ¬ C.Adj (g i) (g j)

/-- the first `m` digits are `< k` and pairwise distinct -/
def injAcc (w k : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | i+1, acc => Nat.blt (dig w i) k && !(tb acc (dig w i)) &&
      injAcc w k i (Nat.lor acc (Nat.shiftLeft 1 (dig w i)))

theorem injAcc_spec {w k : Nat} : ∀ (m acc : Nat), injAcc w k m acc = true →
    (∀ i, i < m → dig w i < k ∧ tb acc (dig w i) = false) ∧
    (∀ i j, i < m → j < m → dig w i = dig w j → i = j) := by
  intro m
  induction m with
  | zero =>
    intro acc _
    exact ⟨fun i hi => absurd hi (by omega), fun i j hi => absurd hi (by omega)⟩
  | succ m ih =>
    intro acc h
    simp only [injAcc, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨ia, ib⟩ := ih _ h3
    have key : ∀ i, i < m → dig w m ≠ dig w i ∧ tb acc (dig w i) = false := by
      intro i hi
      have t := (ia i hi).2
      rw [tb_or_shl] at t
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at t
      exact ⟨t.2, t.1⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
      · exact ⟨(ia i l).1, (key i l).2⟩
      · exact ⟨h1, h2⟩
    · intro i j hi hj e
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with li | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lj | rfl
      · exact ib i j li lj e
      · exact absurd e.symm (key i li).1
      · exact absurd e (key j lj).1
      · rfl

/-- injective digit map as an embedding -/
def digEmb {m k : Nat} (w : Nat) (h : injAcc w k m 0 = true) : Fin m ↪ Fin k :=
  ⟨fun i => ⟨dig w i.val, ((injAcc_spec _ _ h).1 i.val i.isLt).1⟩, fun a b e =>
    Fin.ext ((injAcc_spec _ _ h).2 _ _ a.isLt b.isLt (congrArg Fin.val e))⟩

def avoid (R : Nat → Nat → Bool) (w : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | x :: r => !(R (digs w x.1) (digs w x.2)) && avoid R w r

theorem avoid_spec {R : Nat → Nat → Bool} {w : Nat} : ∀ (L : List (Nat × Nat)),
    avoid R w L = true → ∀ x ∈ L, R (digs w x.1) (digs w x.2) = false := by
  intro L
  induction L with
  | nil => intro _ x hx; exact absurd hx (by simp)
  | cons y r ih =>
    intro h x hx
    simp only [avoid, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

/-- template edges `i < j`, as pairs of digit offsets -/
def gEdgesAux (n pat : Nat) : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, acc => acc
  | a+1, m, acc => gEdgesAux n pat a m (gRow n pat a m acc)
where gRow (n pat a : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | b+1, acc => gRow n pat a b
      (cond (Nat.blt a b && !(tb pat (Nat.add (Nat.mul a n) b)))
        ((Nat.mul 4 a, Nat.mul 4 b) :: acc) acc)

def gEdges (n pat : Nat) : List (Nat × Nat) := gEdgesAux n pat n n []

theorem gRow_mono {n pat a : Nat} : ∀ (m : Nat) (acc : List (Nat × Nat)) x,
    x ∈ acc → x ∈ gEdgesAux.gRow n pat a m acc := by
  intro m
  induction m with
  | zero => intro acc x hx; exact hx
  | succ m ih =>
    intro acc x hx
    apply ih
    cases (Nat.blt a m && !(tb pat (Nat.add (Nat.mul a n) m))) <;> simp [hx]

theorem gRow_mem {n pat a : Nat} : ∀ (m : Nat) (acc : List (Nat × Nat)) b, b < m → a < b →
    pat.testBit (a*n+b) = false → (Nat.mul 4 a, Nat.mul 4 b) ∈ gEdgesAux.gRow n pat a m acc := by
  intro m
  induction m with
  | zero => intro acc b hb; omega
  | succ m ih =>
    intro acc b hb hab hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with l | rfl
    · exact ih _ b l hab hp
    · show _ ∈ gEdgesAux.gRow n pat a b
        (cond (Nat.blt a b && !(tb pat (Nat.add (Nat.mul a n) b))) ((Nat.mul 4 a, Nat.mul 4 b) :: acc) acc)
      apply gRow_mono
      have t : tb pat (Nat.add (Nat.mul a n) b) = false := by rw [tb_eq]; exact hp
      have u : Nat.blt a b = true := Nat.blt_eq.mpr hab
      rw [t, u]; simp

theorem gAux_mono {n pat m : Nat} : ∀ (M : Nat) (acc : List (Nat × Nat)) x,
    x ∈ acc → x ∈ gEdgesAux n pat M m acc := by
  intro M
  induction M with
  | zero => intro acc x hx; exact hx
  | succ M ih => intro acc x hx; exact ih _ x (gRow_mono _ _ x hx)

theorem gAux_mem {n pat m : Nat} : ∀ (M : Nat) (acc : List (Nat × Nat)) a b, a < M → b < m →
    a < b → pat.testBit (a*n+b) = false → (Nat.mul 4 a, Nat.mul 4 b) ∈ gEdgesAux n pat M m acc := by
  intro M
  induction M with
  | zero => intro acc a b ha; omega
  | succ M ih =>
    intro acc a b ha hb hab hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with l | rfl
    · exact ih _ a b l hb hab hp
    · show _ ∈ gEdgesAux n pat a m (gEdgesAux.gRow n pat a m acc)
      exact gAux_mono _ _ _ (gRow_mem _ _ b hb hab hp)

def embOK (n k1 : Nat) (R : Nat → Nat → Bool) (w : Nat) (ge : List (Nat × Nat)) : Bool :=
  injAcc w k1 n 0 && avoid R w ge

theorem emb_found {n pat N k1 : Nat} {R : Nat → Nat → Bool} {w : Nat}
    (h : embOK n k1 R w (gEdges n pat) = true) (C : SimpleGraph (Fin N)) (l : Fin k1 ↪ Fin N)
    (hl : ∀ i j : Fin k1, C.Adj (l i) (l j) → R i.val j.val = true) : Found n pat C := by
  simp only [embOK, Bool.and_eq_true] at h
  obtain ⟨hinj, hed⟩ := h
  let d := digEmb (m := n) (k := k1) w hinj
  refine ⟨d.trans l, ?_⟩
  intro i j lt miss adj
  have r := hl (d i) (d j) adj
  have mem : (Nat.mul 4 i.val, Nat.mul 4 j.val) ∈ gEdges n pat :=
    gAux_mem _ _ _ _ i.isLt j.isLt lt miss
  have t := avoid_spec _ hed _ mem
  change R (dig w i.val) (dig w j.val) = true at r
  change R (dig w i.val) (dig w j.val) = false at t
  rw [t] at r; exact Bool.noConfusion r

/-! ## Minimum-degree peeling -/

open Classical in
/-- degree of `y` inside `P` -/
noncomputable def degP {N : Nat} (C : SimpleGraph (Fin N)) (P : Finset (Fin N)) (y : Fin N) : Nat :=
  (P.filter (fun z => C.Adj y z)).card

/-- `P` arises from the full vertex set by repeatedly deleting a vertex of minimum degree -/
inductive Peel {N : Nat} (C : SimpleGraph (Fin N)) : Finset (Fin N) → Prop
  | top : Peel C univ
  | step (P : Finset (Fin N)) (x : Fin N) : Peel C P → x ∈ P →
      (∀ y ∈ P, degP C P x ≤ degP C P y) → Peel C (P.erase x)

theorem exists_peel {N : Nat} (C : SimpleGraph (Fin N)) :
    ∀ m, m ≤ N → ∃ P : Finset (Fin N), P.card = N - m ∧ Peel C P := by
  intro m
  induction m with
  | zero => intro _; exact ⟨univ, by simp, Peel.top⟩
  | succ m ih =>
    intro hm
    obtain ⟨P, hc, hp⟩ := ih (by omega)
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx, hmin⟩ := P.exists_min_image (degP C P) hne
    refine ⟨P.erase x, ?_, Peel.step P x hp hx hmin⟩
    rw [card_erase_of_mem hx]; omega

def GoodP (n pat N k : Nat) (R : Nat → Nat → Prop) : Prop :=
  ∀ C : SimpleGraph (Fin N), C.CliqueFree 3 → ∀ P : Finset (Fin N), Peel C P → P.card = k →
    ∀ l : Fin k ↪ Fin N, (∀ i, l i ∈ P) →
      (∀ i j : Fin k, C.Adj (l i) (l j) → R i.val j.val) → Found n pat C

open Classical in
/-- degree of label `i` inside the labelled set -/
noncomputable def degIn {N k : Nat} (C : SimpleGraph (Fin N)) (l : Fin k ↪ Fin N) (i : Fin k) : Nat :=
  (univ.filter (fun j => C.Adj (l i) (l j))).card

theorem image_eq {N k : Nat} {P : Finset (Fin N)} (l : Fin k ↪ Fin N) (mem : ∀ i, l i ∈ P)
    (card : P.card = k) : univ.map l = P := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨i, -, rfl⟩ := mem_map.mp hy
    exact mem i
  · rw [card_map, card_univ, Fintype.card_fin, card]

theorem degIn_eq {N k : Nat} (C : SimpleGraph (Fin N)) {P : Finset (Fin N)} (l : Fin k ↪ Fin N)
    (mem : ∀ i, l i ∈ P) (card : P.card = k) (i : Fin k) : degIn C l i = degP C P (l i) := by
  classical
  unfold degIn degP
  rw [← image_eq l mem card, filter_map, card_map]
  congr 1

/-- the graph on `k+1` labels after adding a vertex (label `k`) with neighbourhood `S` -/
def expS (k : Nat) (R : Nat → Nat → Prop) (S : Nat → Prop) (i j : Nat) : Prop :=
  if i = k then j ≠ k ∧ S j else if j = k then S i else R i j ∧ ¬ (S i ∧ S j)

def BoxGood (n pat N k h : Nat) (S : Nat → Prop) : Prop :=
  ∀ C : SimpleGraph (Fin N), C.CliqueFree 3 → ∀ P : Finset (Fin N), Peel C P → P.card = k+1 →
    ∀ l : Fin (k+1) ↪ Fin N, (∀ i, l i ∈ P) →
      (∀ i j : Fin (k+1), C.Adj (l i) (l j) → expS k (fun a b => hb h a b = true) S i.val j.val) →
      (∀ j : Fin (k+1), j.val < k → S j.val → C.Adj (l (Fin.last k)) (l j)) →
      (∀ i, degIn C l (Fin.last k) ≤ degIn C l i) → Found n pat C

theorem step {n pat N k h : Nat} (hk : k < N)
    (box : ∀ S : Nat → Prop, (∀ i, S i → i < k) → BoxGood n pat N k h S) :
    GoodP n pat N k (fun a b => hb h a b = true) := by
  classical
  intro C tri P hP hcard l mem hl
  cases hP with
  | top => rw [card_univ, Fintype.card_fin] at hcard; omega
  | step P' x hP' hx hmin =>
    have xnot : ∀ i, l i ≠ x := fun i e => by
      have := mem i; rw [e] at this; simp at this
    have card' : P'.card = k+1 := by
      have := card_pos.mpr ⟨x, hx⟩
      rw [card_erase_of_mem hx] at hcard; omega
    let l' : Fin (k+1) → Fin N := fun i => if hi : i.val < k then l ⟨i.val, hi⟩ else x
    have l'inj : Function.Injective l' := by
      intro a b e
      simp only [l'] at e
      by_cases ha : a.val < k <;> by_cases hb' : b.val < k
      · rw [dif_pos ha, dif_pos hb'] at e
        exact Fin.ext (by simpa using congrArg Fin.val (l.injective e))
      · rw [dif_pos ha, dif_neg hb'] at e; exact absurd e (xnot _)
      · rw [dif_neg ha, dif_pos hb'] at e; exact absurd e.symm (xnot _)
      · exact Fin.ext (by omega)
    let L : Fin (k+1) ↪ Fin N := ⟨l', l'inj⟩
    have Lmem : ∀ i, L i ∈ P' := by
      intro i
      change l' i ∈ P'
      simp only [l']
      split
      · exact mem_of_mem_erase (mem _)
      · exact hx
    have Llast : L (Fin.last k) = x := by
      change l' (Fin.last k) = x
      simp [l']
    let S : Nat → Prop := fun j => ∃ hj : j < k, C.Adj x (l ⟨j, hj⟩)
    apply box S (fun i hi => hi.1) C tri P' hP' card' L Lmem
    · intro i j adj
      change C.Adj (l' i) (l' j) at adj
      simp only [l'] at adj
      unfold expS
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · rw [dif_pos hi, dif_pos hj] at adj
        rw [if_neg (by omega), if_neg (by omega)]
        refine ⟨hl _ _ adj, ?_⟩
        rintro ⟨⟨_, si⟩, ⟨_, sj⟩⟩
        apply tri {x, l ⟨i.val, hi⟩, l ⟨j.val, hj⟩}
        rw [is3Clique_triple_iff]
        exact ⟨si, sj, adj⟩
      · rw [dif_pos hi, dif_neg hj] at adj
        have : j.val = k := by omega
        rw [if_neg (by omega), if_pos this]
        exact ⟨hi, adj.symm⟩
      · rw [dif_neg hi, dif_pos hj] at adj
        have : i.val = k := by omega
        rw [if_pos this]
        exact ⟨by omega, hj, adj⟩
      · rw [dif_neg hi, dif_neg hj] at adj
        exact absurd adj (C.loopless.irrefl x)
    · intro j hj sj
      rw [Llast]
      obtain ⟨_, a⟩ := sj
      change C.Adj x (l' j)
      simp only [l', dif_pos hj]
      exact a
    · intro i
      rw [degIn_eq C L Lmem card', degIn_eq C L Lmem card', Llast]
      exact hmin _ (Lmem i)

/-! ## Boxes -/

/-- box graph on `k+1` labels: edges inside `lo` removed, label `k` joined to `hi` -/
def xb (k h lo hi i j : Nat) : Bool :=
  cond (Nat.beq i k) (!(Nat.beq j k) && tb hi j)
    (cond (Nat.beq j k) (tb hi i) (hb h i j && !(tb lo i && tb lo j)))

def Fits (lo hi : Nat) (S : Nat → Prop) : Prop :=
  ∀ i, (tb lo i = true → S i) ∧ (S i → tb hi i = true)

theorem xb_sub {k h lo hi : Nat} {S : Nat → Prop} (fit : Fits lo hi S) (a b : Nat)
    (e : expS k (fun a b => hb h a b = true) S a b) : xb k h lo hi a b = true := by
  unfold expS at e
  unfold xb
  cases hak : Nat.beq a k
  · have ha : a ≠ k := Nat.ne_of_beq_eq_false hak
    rw [if_neg ha] at e
    cases hbk : Nat.beq b k
    · have hb' : b ≠ k := Nat.ne_of_beq_eq_false hbk
      rw [if_neg hb'] at e
      obtain ⟨r, ns⟩ := e
      simp only [cond_false, Bool.and_eq_true, Bool.not_eq_true', r, true_and]
      by_contra hc
      simp only [Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hc
      exact ns ⟨(fit a).1 hc.1, (fit b).1 hc.2⟩
    · have hb' : b = k := Nat.eq_of_beq_eq_true hbk
      rw [if_pos hb'] at e
      simpa using (fit a).2 e
  · have ha : a = k := Nat.eq_of_beq_eq_true hak
    rw [if_pos ha] at e
    have hbk : Nat.beq b k = false := by
      cases hq : Nat.beq b k
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hq) e.1
    simp only [cond_true, hbk, Bool.not_false, Bool.true_and]
    exact (fit b).2 e.2

/-! ## Into a host of the next level -/

def intoOK (k1 : Nat) (R : Nat → Nat → Bool) (M w : Nat) : Bool :=
  injAcc w k1 k1 0 && allLt k1 (fun a => allLt k1 (fun b => !(R a b) || hb M (dig w a) (dig w b)))

theorem into_found {n pat N k1 : Nat} {R : Nat → Nat → Bool} {M w : Nat}
    (h : intoOK k1 R M w = true) (good : GoodP n pat N k1 (fun a b => hb M a b = true))
    (C : SimpleGraph (Fin N)) (tri : C.CliqueFree 3) (P : Finset (Fin N)) (hP : Peel C P)
    (card : P.card = k1) (l : Fin k1 ↪ Fin N) (mem : ∀ i, l i ∈ P)
    (hl : ∀ i j : Fin k1, C.Adj (l i) (l j) → R i.val j.val = true) : Found n pat C := by
  simp only [intoOK, Bool.and_eq_true] at h
  obtain ⟨hinj, hed⟩ := h
  let d := digEmb (m := k1) (k := k1) w hinj
  let p : Fin k1 ≃ Fin k1 := Equiv.ofBijective d ⟨d.injective, Finite.surjective_of_injective d.injective⟩
  apply good C tri P hP card (p.symm.toEmbedding.trans l) (fun i => mem _)
  intro a b adj
  have r := hl (p.symm a) (p.symm b) adj
  have t := allLt_spec (allLt_spec hed (p.symm a).val (p.symm a).isLt) (p.symm b).val (p.symm b).isLt
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at t
  rcases t with t | t
  · rw [t] at r; exact Bool.noConfusion r
  · have ea : dig w (p.symm a).val = a.val := congrArg Fin.val (p.apply_symm_apply a)
    have eb : dig w (p.symm b).val = b.val := congrArg Fin.val (p.apply_symm_apply b)
    rw [ea, eb] at t; exact t

/-! ## The bit-stream checker -/

/-- split vertex: the label in `hi \ lo` with most host-neighbours in `hi` (plus one; 0 = none) -/
def pickAux (k h lo hi : Nat) : Nat → Nat → Nat → Nat
  | 0, best, _ => best
  | i+1, best, bc =>
    let c := cntLt (fun j => tb hi j && hb h i j) k
    let ok := tb hi i && !(tb lo i) && Nat.blt bc c
    pickAux k h lo hi i (cond ok (Nat.add i 1) best) (cond ok c bc)

def pickV (k h lo hi : Nat) : Nat := Nat.sub (pickAux k h lo hi k 0 0) 1

def runE (n k h : Nat) (ge : List (Nat × Nat)) (lo hi r : Nat) : Option Nat :=
  cond (embOK n (k+1) (xb k h lo hi) r ge) (some (Nat.shiftRight r (Nat.mul 4 n))) none

def runI (k h ib : Nat) (tg : List Nat) (lo hi r : Nat) : Option Nat :=
  match tg[Nat.land r (Nat.sub (Nat.pow 2 ib) 1)]? with
  | none => none
  | some M => cond (intoOK (k+1) (xb k h lo hi) M (Nat.shiftRight r ib))
      (some (Nat.shiftRight r (Nat.add ib (Nat.mul 4 (k+1))))) none

def runD (k h lo hi r : Nat) : Option Nat :=
  cond (Nat.blt (Nat.land r 15) k &&
      Nat.blt (cntLt (xb k h lo hi (Nat.land r 15)) (k+1))
        (cntLt (fun j => Nat.blt j k && tb lo j) (k+1)))
    (some (Nat.shiftRight r 4)) none

def run (n k h ib : Nat) (ge : List (Nat × Nat)) (tg : List Nat) :
    Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | f+1, bs, lo, hi =>
    cond (Nat.beq (Nat.land bs 3) 0)
      (cond (tb hi (pickV k h lo hi))
        (match run n k h ib ge tg f (Nat.shiftRight bs 2) lo
            (Nat.xor hi (Nat.shiftLeft 1 (pickV k h lo hi))) with
          | none => none
          | some r2 => run n k h ib ge tg f r2 (Nat.lor lo (Nat.shiftLeft 1 (pickV k h lo hi))) hi)
        none)
      (cond (Nat.beq (Nat.land bs 3) 1) (runE n k h ge lo hi (Nat.shiftRight bs 2))
        (cond (Nat.beq (Nat.land bs 3) 2) (runI k h ib tg lo hi (Nat.shiftRight bs 2))
          (runD k h lo hi (Nat.shiftRight bs 2))))

theorem runD_sound {n pat N k h lo hi r r' : Nat} (hr : runD k h lo hi r = some r') (S : Nat → Prop)
    (fit : Fits lo hi S) : BoxGood n pat N k h S := by
  classical
  intro C tri P hP card l mem hl hS hdeg
  exfalso
  unfold runD at hr
  cases hc : (Nat.blt (Nat.land r 15) k &&
      Nat.blt (cntLt (xb k h lo hi (Nat.land r 15)) (k+1))
        (cntLt (fun j => Nat.blt j k && tb lo j) (k+1)))
  · rw [hc] at hr; simp at hr
  simp only [Bool.and_eq_true, Nat.blt_eq] at hc
  obtain ⟨hi', hlt⟩ := hc
  set i := Nat.land r 15
  let I : Fin (k+1) := ⟨i, by omega⟩
  have up : degIn C l I ≤ cntLt (xb k h lo hi i) (k+1) := by
    rw [← cntLt_card]
    apply card_le_card
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact xb_sub fit _ _ (hl I j hj)
  have down : cntLt (fun j => Nat.blt j k && tb lo j) (k+1) ≤ degIn C l (Fin.last k) := by
    rw [← cntLt_card]
    apply card_le_card
    intro j hj
    simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, Nat.blt_eq] at hj ⊢
    exact hS j hj.1 ((fit j.val).1 hj.2)
  have := hdeg I
  omega

theorem run_sound {n pat N k h ib : Nat} {tg : List Nat}
    (good : ∀ M ∈ tg, GoodP n pat N (k+1) (fun a b => hb M a b = true)) :
    ∀ (f bs lo hi r : Nat), run n k h ib (gEdges n pat) tg f bs lo hi = some r →
      ∀ S : Nat → Prop, Fits lo hi S → BoxGood n pat N k h S := by
  intro f
  induction f with
  | zero => intro bs lo hi r hr; simp [run] at hr
  | succ f ih =>
    intro bs lo hi r hr S fit
    simp only [run] at hr
    cases t0 : Nat.beq (Nat.land bs 3) 0
    · rw [t0, cond_false] at hr
      cases t1 : Nat.beq (Nat.land bs 3) 1
      · rw [t1, cond_false] at hr
        cases t2 : Nat.beq (Nat.land bs 3) 2
        · rw [t2, cond_false] at hr
          exact runD_sound hr S fit
        · rw [t2, cond_true] at hr
          intro C tri P hP card l mem hl _ _
          unfold runI at hr
          split at hr
          · simp at hr
          · rename_i M hM
            cases hc : intoOK (k+1) (xb k h lo hi) M (Nat.shiftRight (Nat.shiftRight bs 2) ib)
            · rw [hc] at hr; simp at hr
            · exact into_found hc (good M (List.mem_of_getElem? hM)) C tri P hP card l mem
                (fun i j adj => xb_sub fit _ _ (hl i j adj))
      · rw [t1, cond_true] at hr
        intro C tri P hP card l mem hl _ _
        unfold runE at hr
        cases hc : embOK n (k+1) (xb k h lo hi) (Nat.shiftRight bs 2) (gEdges n pat)
        · rw [hc] at hr; simp at hr
        · exact emb_found hc C l (fun i j adj => xb_sub fit _ _ (hl i j adj))
    · rw [t0, cond_true] at hr
      set v := pickV k h lo hi
      cases hv : tb hi v
      · rw [hv, cond_false] at hr; simp at hr
      rw [hv, cond_true] at hr
      split at hr
      · simp at hr
      · rename_i r2 h1
        classical
        by_cases sv : S v
        · apply ih _ _ _ _ hr S
          intro i
          refine ⟨fun hlo => ?_, (fit i).2⟩
          rw [tb_or_shl] at hlo
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hlo
          rcases hlo with hlo | rfl
          · exact (fit i).1 hlo
          · exact sv
        · apply ih _ _ _ _ h1 S
          intro i
          refine ⟨(fit i).1, fun si => ?_⟩
          rw [tb_xor_shl, (fit i).2 si]
          have : v ≠ i := fun e => sv (e ▸ si)
          simp [this]

/-! ## Levels -/

def AllGood (n pat N k : Nat) (L : List Nat) : Prop :=
  ∀ M ∈ L, GoodP n pat N k (fun a b => hb M a b = true)

def lvl (n k ib : Nat) (ge : List (Nat × Nat)) (tg : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | h :: hs, b :: bs =>
    (run n k h ib ge tg (k+1) b 0 (Nat.sub (Nat.pow 2 k) 1)).isSome && lvl n k ib ge tg hs bs
  | _, _ => false

theorem lvl_sound {n pat N k ib : Nat} {tg : List Nat} {ge : List (Nat × Nat)} (hk : k < N)
    (hge : ge = gEdges n pat) (good : AllGood n pat N (k+1) tg) :
    ∀ (hs bs : List Nat), lvl n k ib ge tg hs bs = true → AllGood n pat N k hs := by
  subst hge
  intro hs
  induction hs with
  | nil => intro _ _ M hM; exact absurd hM (by simp)
  | cons h hs ih =>
    intro bs c
    cases bs with
    | nil => simp [lvl] at c
    | cons b bs =>
      simp only [lvl, Bool.and_eq_true] at c
      intro M hM
      rcases List.mem_cons.mp hM with rfl | hM
      · apply step hk
        intro S hS
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp c.1
        apply run_sound good _ _ _ _ r hr S
        intro i
        refine ⟨fun h0 => ?_, fun si => ?_⟩
        · rw [tb_eq] at h0; simp at h0
        · have e : Nat.sub (Nat.pow 2 k) 1 = 2^k - 1 := rfl
          rw [tb_eq, e, Nat.testBit_two_pow_sub_one]; simpa using hS i si
      · exact ih bs c.2 M hM

theorem allGood_nil (n pat N k : Nat) : AllGood n pat N k [] := fun M hM => absurd hM (by simp)

theorem allGood_append {n pat N k : Nat} {A B : List Nat} (a : AllGood n pat N k A)
    (b : AllGood n pat N k B) : AllGood n pat N k (A ++ B) := by
  intro M hM
  rcases List.mem_append.mp hM with h | h
  · exact a M h
  · exact b M h

theorem found_of {n pat N : Nat} (g0 : AllGood n pat N 0 [0]) (C : SimpleGraph (Fin N))
    (tri : C.CliqueFree 3) : Found n pat C := by
  obtain ⟨P, hc, hp⟩ := exists_peel C N le_rfl
  exact g0 0 (by simp) C tri P hp (by simpa using hc) (Function.Embedding.ofIsEmpty)
    (fun i => i.elim0) (fun i => i.elim0)

/-! ## Certificate for the second eight-vertex mask
The enclosing graph on each level is triangle-free. Each split specifies
membership of a further old vertex in the neighbourhood of the added vertex.
At a transfer leaf one may saturate the current triangle-free graph by
adding edges, one at a time, without producing a triangle, and identify
isomorphic results. Only the embeddings into the resulting listed graphs
are needed by the checker. -/
namespace Dc
noncomputable def GE : List (Nat × Nat) := [(0,4),(0,8),(0,12),(0,16),(0,20),(0,24),(0,28),(4,8),(4,16),(4,24),(4,28),(8,24),(8,28),(12,20),(12,24),(12,28),(16,28),(20,28),(24,28)]
theorem geq : GE = gEdges 8 70781333153792 := by decide +kernel
noncomputable def L0_0 : List Nat := [0x0]
noncomputable def L0 : List Nat := L0_0
noncomputable def L1_0 : List Nat := [0x0]
noncomputable def L1 : List Nat := L1_0
noncomputable def L2_0 : List Nat := [0x10002]
noncomputable def L2 : List Nat := L2_0
noncomputable def L3_0 : List Nat := [0x100010006]
noncomputable def L3 : List Nat := L3_0
noncomputable def L4_0 : List Nat := [0x6000900090006,0x100010001000e]
noncomputable def L4 : List Nat := L4_0
noncomputable def L5_0 : List Nat := [0x60006001900190006,0x30006000900180014,0x1000100010001001e]
noncomputable def L5 : List Nat := L5_0
noncomputable def L6_0 : List Nat := [0x1900260026001900190026,0x600060006003900390006,0x300060006001900380024,0x10001000100010001003e]
noncomputable def L6 : List Nat := L6_0
noncomputable def L7_0 : List Nat := [0x19001900660066001900190066,0x3001900260026001900580064,0x6000600060006007900790006,0x3000600060006003900780044,0x3000300060006001900780064,0x100010001000100010001007e]
noncomputable def L7 : List Nat := L7_0
noncomputable def L8_0 : List Nat := [0x660099009900660066009900990066,0x190019001900e600e60019001900e6,0x300190019006600660019009800e4,0x700190019006600660098009800e0,0x30003001900260026001900d800e4,0x4c00830019002600a2009100580064,0x6000600060006000600f900f90006]
noncomputable def L8_1 : List Nat := [0x30006000600060006007900f80084,0x30003000600060006003900f800c4,0x100010001000100010001000100fe]
noncomputable def L8 : List Nat := L8_0 ++ L8_1
noncomputable def L9_0 : List Nat := [0x6600660199019900660066019901990066,0x300660099009900660066009901980164,0x700660099009900660066019801980160]
noncomputable def L9_1 : List Nat := [0x1900190019001901e601e60019001901e6,0x300190019001900e600e60019011801e4,0x700190019001900e600e60118011801e0,0x3000300190019006600660019019801e4]
noncomputable def L9_2 : List Nat := [0x7000700190019006600660198019801e0,0x8c010300190019006601620111009800e4,0x2a000700190111006601440098019000e0,0x300030003001900260026001901d801e4,0x60006000600060006000601f901f90006,0x30006000600060006000600f901f80104,0x300030006000600060006007901f80184,0x300030003000600060006003901f801c4]
noncomputable def L9 : List Nat := L9_0 ++ L9_1 ++ L9_2
noncomputable def L10_0 : List Nat := [0x199026602660199019902660266019901990266]
noncomputable def L10_1 : List Nat := [0x66006600660399039900660066039903990066]
noncomputable def L10_2 : List Nat := [0x3006600660199019900660066019903980264,0xb006600660199019900660264019903900264]
noncomputable def L10_3 : List Nat := [0x7006600660199019900660066039803980260,0x3000300660099009900660066009903980364]
noncomputable def L10_4 : List Nat := [0x7000700660099009900660066039803980360,0x10c020300660099009900660262029101980164]
noncomputable def L10_5 : List Nat := [0x12c020300660099029100660242029101980164,0xf000f00660099009900660360039003900360]
noncomputable def L10_6 : List Nat := [0x2a000700660099029100660244019803900160,0x19001900190019001903e603e60019001903e6,0x3001900190019001901e601e60019021803e4,0x7001900190019001901e601e60218021803e0,0x3000300190019001900e600e60019031803e4,0x7000700190019001900e600e60318031803e0]
noncomputable def L10_7 : List Nat := [0x10c020300190019001900e602e20211011801e4,0x12c020300190019021100e602c20211011801e4,0x2a000700190019021100e602c40118031001e0,0x168020700190211021100e602860118011801e0,0x118020700190019001902e602e60118011801e0]
noncomputable def L10_8 : List Nat := [0x2a0007000700190211006602440198039001e0,0xb0008c030300190209024601620111009800e4,0x34002a000700190301024201440288019000e0]
noncomputable def L10 : List Nat := L10_0 ++ L10_1 ++ L10_2 ++ L10_3 ++ L10_4 ++ L10_5 ++ L10_6 ++ L10_7 ++ L10_8
noncomputable def L11_0 : List Nat := [0x1990199066606660199019906660666019901990666]
noncomputable def L11_1 : List Nat := [0x30199026602660199019902660266019905980664]
noncomputable def L11_2 : List Nat := [0xb0199026602660199019902660664019905900664]
noncomputable def L11_3 : List Nat := [0xf0199026602660199019902660660059005900660]
noncomputable def L11_4 : List Nat := [0x660066006600660799079900660066079907990066,0x30066006600660399039900660066039907980464,0xb0066006600660399039900660464039907900464,0x1b0066006600660399039904640464039907800464]
noncomputable def L11_5 : List Nat := [0x70066006600660399039900660066079807980460,0x30003006600660199019900660066019907980664,0xb000b006600660199019900660664019907900664,0x20c0403006600660199019900660462059103980264]
noncomputable def L11_6 : List Nat := [0x21c0403006600660199019904620462058103980264,0x70007006600660199019900660066079807980660,0x22c0403006600660199059100660442059103980264]
noncomputable def L11_7 : List Nat := [0xf000f006600660199019900660660079007900660,0x15000b006600660199019904620264058803900660]
noncomputable def L11_8 : List Nat := [0x294040b006604620199019904620264050903900264,0x2a0007006600660199059100660444039807900260,0x30c0403040300660099009900660462049103980364]
noncomputable def L11_9 : List Nat := [0x10a0007040500660099009900660464039806900360,0x29010c022300660099059000660642029101980544]
noncomputable def L11_10 : List Nat := [0x130010c060300660099048904460262029101980164]
noncomputable def L11_11 : List Nat := [0x134011c060300660099048906420262068101980164,0x7012c020300660099029100660242069005980560]
noncomputable def L11_12 : List Nat := [0x49012c024300660590029100660602029101980524,0x34002a000700660099068104420244058803900160,0x20c04b0008c030300190209024605620511009800e4]
noncomputable def L11 : List Nat := L11_0 ++ L11_1 ++ L11_2 ++ L11_3 ++ L11_4 ++ L11_5 ++ L11_6 ++ L11_7 ++ L11_8 ++ L11_9 ++ L11_10 ++ L11_11 ++ L11_12
noncomputable def L12_0 : List Nat := [0x66609990999066606660999099906660666099909990666]
noncomputable def L12_1 : List Nat := [0x199019901990e660e66019901990e660e66019901990e66,0x301990199066606660199019906660666019909980e64]
noncomputable def L12_2 : List Nat := [0x701990199066606660199019906660666099809980e60,0x2701990199066606660199099806660666099809980e40]
noncomputable def L12_3 : List Nat := [0xb01990199066606660199019906660e64019909900e64,0xf01990199066606660199019906660e60099009900e60,0x30003019902660266019901990266026601990d980e64,0xb000b0199026602660199019902660e6401990d900e64,0x40c08030199026602660199019902660a62099105980664]
noncomputable def L12_4 : List Nat := [0x41c0803019902660266019901990a620a62098105980664,0x7000b019902660266019901990266066409980d900e60,0xf000f0199026602660199019902660e600d900d900e60,0x15000b019902660266019901990a620664098805900e60,0x494080b019902660a62019901990a620664090905900664,0x434080b019902660266019909890a420664098905900664,0x33000f019902660266019909880a44066005900d800e40]
noncomputable def L12_5 : List Nat := [0x4f0080f019902660a06090909090a060660059005900660,0x2a8021c0c03006608460199091104620c42058103980264,0x4a80815000b006608460199091104620a44058803900660,0xa10015000b006608460199091804620264058803900e40,0x170294040b00660462019901990c6002640d080b800a60]
noncomputable def L12_6 : List Nat := [0x630090a0807040500660099088908460464039806900360,0x6500829090c022300660889059008260642029101980544,0x2700039090c0223006608890d800c060642029101980544,0x1c00130010c0e0308260819048904460262029101980164]
noncomputable def L12 : List Nat := L12_0 ++ L12_1 ++ L12_2 ++ L12_3 ++ L12_4 ++ L12_5 ++ L12_6
noncomputable def L13_0 : List Nat := [0x666066619991999066606661999199906660666199919990666]
noncomputable def L13_1 : List Nat := [0x3066609990999066606660999099906660666099919981664,0x7066609990999066606660999099906660666199819981660,0x27066609990999066606660999199806660666199819981640,0xf066609990999066606660999099906661660199019901660,0x7806500829090c022300661881158018061602029101980544]
noncomputable def L13 : List Nat := L13_0 ++ L13_1
noncomputable def L14_0 : List Nat := [0x19992666266619991999266626661999199926662666199919992666]
noncomputable def L14 : List Nat := L14_0
noncomputable def L15 : List Nat := []
theorem g15 : AllGood 8 70781333153792 15 15 L15 := allGood_nil _ _ _ _
noncomputable def B14_0 : List Nat := [0x68adb5465a2b9d51668ae7585562ed9a154092bad51664aeb585562eda915418aeb645592eda615492eda5164083dbc40760f6f1c1173ecb80441cf6f201183ecb704483ecb4074083dcb40760f72dc1173ebc80441cf72e01183ebc704483ebc40741cf722c11b3e8c7044b3e8c4074b3e7c40840cef8ecf9f1021033be3b3e7c4084033be3b3e7c4084026ead951433be3b3e7c4084056ead921456ead912433be3b3e7c4084065ead921465ead912462ead915433be3b3e7c4084095ead621495ead612492ead615492ead516433be3b3e7c40840a5e9d6214a5e9d6124a2e9d6154a2e9d5164a2e6d51940]
def c14_0 : Holds (lvl 8 14 0 GE L15 L14_0 B14_0 = true) := ⟨by decide +kernel⟩
theorem g14_0 : AllGood 8 70781333153792 15 14 L14_0 :=
  lvl_sound (by decide) geq g15 L14_0 B14_0 c14_0.out
theorem g14 : AllGood 8 70781333153792 15 14 L14 := g14_0
noncomputable def B13_0 : List Nat := [0x73be3b3d7c40840cef8ecf5f102100cef8ecf5f1021033be3b3d7c408400cef8ecf5f1021033be3b3d7c4084033be3b3d7c40840be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f1021000cef8ecf5f1021033be3b3d7c4084033be3b3d7c40840be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f10210033be3b3d7c40840be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102100be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102102ce5f1021b398c4076ce631c1173dc8b0440839bc40760e6f1c1173dcb80441ce6f201183dcb704483dcb40740839cb40760e72dc1173dbc80441ce72e01183dbc704483dbc40741ce722c11b3d8c7044b3d8c4074b3d7c4084000cef8ecf5f1021033be3b3d7c4084033be3b3d7c40840be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f10210033be3b3d7c40840be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102100be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102102cd9f1021b368c4076cda31c1173dc8b0440836bc40760daf1c1173dcb80441cdaf201183dcb704483dcb40740836cb40760db2dc1173dbc80441cdb2e01183dbc704483dbc40741cdb22c11b3d8c7044b3d8c4074b3d7c40840033be3b3d7c40840be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102100be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102102cd5f1021b358c4076cd631c1173dc8b0440835bc40760d6f1c1173dcb80441cd6f201183dcb704483dcb40740835cb40760d72dc1173dbc80441cd72e01183dbc704483dbc40741cd722c11b3d8c7044b3d8c4074b3d7c408400be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102102cc9f1021b328c4076cca31c1173dc8b0440832bc40760caf1c1173dcb80441ccaf201183dcb704483dcb40740832cb40760cb2dc1173dbc80441ccb2e01183dbc704483dbc40741ccb22c11b3d8c7044b3d8c4074b3d7c408402cc5f1021b318c4076cc631c1173dc8b0440831bc40760c6f1c1173dcb80441cc6f201183dcb704483dcb40740831cb40760c72dc1173dbc80441cc72e01183dbc704483dbc40741cc722c11b3d8c7044b3d8c4074b3d7c40840b3a7c4086cea3101db3a8c7045cf722c11020eaf101d83abc7045cf72e011073abc80460f72dc1120f72d01d020eb2d01d83acb7045cf6f2011073acb80460f6f1c1120f6f101d073ac8b046cf631c112cf63101d2cf5f10210000cef8ecf5f1021033be3b3d7c4084033be3b3d7c40840be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f10210033be3b3d7c40840be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102100be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102102cd9f1021b368c4076cda31c1173dc8b0440836bc40760daf1c1173dcb80441cdaf201183dcb704483dcb40740836cb40760db2dc1173dbc80441cdb2e01183dbc704483dbc40741cdb22c11b3d8c7044b3d8c4074b3d7c40840033be3b3d7c40840be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102100be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102102cd5f1021b358c4076cd631c1173dc8b0440835bc40760d6f1c1173dcb80441cd6f201183dcb704483dcb40740835cb40760d72dc1173dbc80441cd72e01183dbc704483dbc40741cd722c11b3d8c7044b3d8c4074b3d7c408400be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102102cc9f1021b328c4076cca31c1173dc8b0440832bc40760caf1c1173dcb80441ccaf201183dcb704483dcb40740832cb40760cb2dc1173dbc80441ccb2e01183dbc704483dbc40741ccb22c11b3d8c7044b3d8c4074b3d7c408402cc5f1021b318c4076cc631c1173dc8b0440831bc40760c6f1c1173dcb80441cc6f201183dcb704483dcb40740831cb40760c72dc1173dbc80441cc72e01183dbc704483dbc40741cc722c11b3d8c7044b3d8c4074b3d7c40840b397c4086ce63101db398c7045cf722c11020e6f101d839bc7045cf72e0110739bc80460f72dc1120f72d01d020e72d01d839cb7045cf6f20110739cb80460f6f1c1120f6f101d0739c8b046cf631c112cf63101d2cf5f102100033be3b3d7c40840be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102100be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102102cd5f1021b358c4076cd631c1173dc8b0440835bc40760d6f1c1173dcb80441cd6f201183dcb704483dcb40740835cb40760d72dc1173dbc80441cd72e01183dbc704483dbc40741cd722c11b3d8c7044b3d8c4074b3d7c408400be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102102cc9f1021b328c4076cca31c1173dc8b0440832bc40760caf1c1173dcb80441ccaf201183dcb704483dcb40740832cb40760cb2dc1173dbc80441ccb2e01183dbc704483dbc40741ccb22c11b3d8c7044b3d8c4074b3d7c408402cc5f1021b318c4076cc631c1173dc8b0440831bc40760c6f1c1173dcb80441cc6f201183dcb704483dcb40740831cb40760c72dc1173dbc80441cc72e01183dbc704483dbc40741cc722c11b3d8c7044b3d8c4074b3d7c40840b367c4086cda3101db368c7045cf722c11020daf101d836bc7045cf72e0110736bc80460f72dc1120f72d01d020db2d01d836cb7045cf6f20110736cb80460f6f1c1120f6f101d0736c8b046cf631c112cf63101d2cf5f1021000be37e0f72d01d0237e0f6f101d07ecf63101d2cf5f102102cc9f1021b328c4076cca31c1173dc8b0440832bc40760caf1c1173dcb80441ccaf201183dcb704483dcb40740832cb40760cb2dc1173dbc80441ccb2e01183dbc704483dbc40741ccb22c11b3d8c7044b3d8c4074b3d7c408402cc5f1021b318c4076cc631c1173dc8b0440831bc40760c6f1c1173dcb80441cc6f201183dcb704483dcb40740831cb40760c72dc1173dbc80441cc72e01183dbc704483dbc40741cc722c11b3d8c7044b3d8c4074b3d7c40840b357c4086cd63101db358c7045cf722c11020d6f101d835bc7045cf72e0110735bc80460f72dc1120f72d01d020d72d01d835cb7045cf6f20110735cb80460f6f1c1120f6f101d0735c8b046cf631c112cf63101d2cf5f1021002cc5f1021b318c4076cc631c1173dc8b0440831bc40760c6f1c1173dcb80441cc6f201183dcb704483dcb40740831cb40760c72dc1173dbc80441cc72e01183dbc704483dbc40741cc722c11b3d8c7044b3d8c4074b3d7c40840b327c4086cca3101db328c7045cf722c11020caf101d832bc7045cf72e0110732bc80460f72dc1120f72d01d020cb2d01d832cb7045cf6f20110732cb80460f6f1c1120f6f101d0732c8b046cf631c112cf63101d2cf5f102100b317c4086cc63101db318c7045cf722c11020c6f101d831bc7045cf72e0110731bc80460f72dc1120f72d01d020c72d01d831cb7045cf6f20110731cb80460f6f1c1120f6f101d0731c8b046cf631c112cf63101d2cf5f10210372ea61d950c842000]
def c13_0 : Holds (lvl 8 13 0 GE L14 L13_0 B13_0 = true) := ⟨by decide +kernel⟩
theorem g13_0 : AllGood 8 70781333153792 15 13 L13_0 :=
  lvl_sound (by decide) geq g14 L13_0 B13_0 c13_0.out
noncomputable def B13_1 : List Nat := [0x68adb1465a2b9c51668ae7185561dc9a254092bac51664aeb185561dca925418aeb245591dca625491dca52640cf3b4cd7803433b3cd7804440dcb873433b3cd4807470dcb843470dcb834433b3cd4708480dcb743480dcb734480dcb43740,0x696db0865a5b9c21669ae7085561cda2954095bac21665aeb085561dca29541a6eb085591dca265491dca25640ae76e4772895902b9db91dca25640b4cd780342b9db91dca25640b3cd7804440dcb87342b9db91dca25640b3cd4807470dcb843470dcb83442b9db91dca25640b3cd4708480dcb743480dcb734480dcb43740,0x69ad70865a9b5c21655ac2a44991cda526491cda256409ab5c21655ac26849a1cd95264a1cd925641582ae449a1cd65294a1cd6259451ba096264736949924736895900ae76d791cda256402b9db5e4736895900b4d8c70342b9db5e4736895900b3d8c704440dcb87342b9db5e4736895900b3d8c407470dcb843470dcb83442b9db5e4736895900b3d7c408480dcb743480dcb734480dcb43740,0x696db0865a5b9c21669ae7085561cda2954095bac21665aeb085561dca29541a6eb085591dca265491dca2564078cba3045e32e4c1178cb6304647728959033b7d8c3044b3cd78044b0cd7834433b4d8c3074b3cd48074b0cd4837470dcb384433b4d7c3084b3cd47084b0cd4738480dcb374480dcb34740,0x6e8d63049957c4b105b4da8d63651045c79b305e8c23651005e2d19f08d87c6ab326d72074c9022d19f08d74cb98305ee5334c1022d19f08d87c6ab3262e9b34c908b467c2362d90b5cd00ba358c12655f12c41793b4c1067158368532ac2365d021f1aacc9793b4c104b196b6c5074cb98305f10e76c1087c6ab326318eb6c92310eb6dd00]
def c13_1 : Holds (lvl 8 13 0 GE L14 L13_1 B13_1 = true) := ⟨by decide +kernel⟩
theorem g13_1 : AllGood 8 70781333153792 15 13 L13_1 :=
  lvl_sound (by decide) geq g14 L13_1 B13_1 c13_1.out
theorem g13 : AllGood 8 70781333153792 15 13 L13 := allGood_append (g13_0) g13_1
noncomputable def B12_0 : List Nat := [0x19e79e78e38e3c3210ba987654900004f3cefbefbf864361530eca92000279d34d34f0c86e2a41d952400139e79e7e190dc54b832a48000c30c3c230a9b8657419005f7de195370cae8426e02fbc32a6e159d084dc178654dc293a309b8c052b8a97461376010dc54ba329a80000bef8df4cf0c3296e259d084dc0005f1be99e18652dc493a309b800237d33c3c05ab829746137000db6db7865416330eca92006db6f0caac0661d9524036de1955c0c83b2a481bc32ab819706549184775210cae832c02ab81974653500005f1be99e18652dc14ba309b800237d33c3c05ab892746137000baebaf865417230eca92005d75f0caac2461d952402ebe1955c4883b2a4817c32ab891706549184775300cae832c02ab89174653500011be99e1e02d5c4b3a109b8002cb2cbc32a0b9687154900165978655612d0e2a9200b2f0caae2581c552405e1955c4b380aa48c23ba98765041960155c4b3a0a9a800071c71f0ca82e5a1d45240038e3e195584b43a8a4801c7c32ab89607514900f8655712ce0a292308eea61d9500658055712ce8a26a002baeb0acb9687524317015d615972b0ec4862e0ac2b2e561c990c5c62859543cb218bb082c6a1e590d54015d61596b30ec4862e0ac2b2d661c990c5c6285d143cb218bb082e861e590d540561596a50f2c862e3142ea61c990c5d8417530e2c86aa0c50ba9876243176105d4c3b0a1aa8c20ba9876543156085d4c3b2a191800002fbe37d33c30c5ab89674213700017c6fa678618b57124e8c26e0008df4cf0f0296e0a5d184dc0036db6de1d1058cc3b2a4801b6dbc3a2b01987654900db7874570320eca9206f0e8ae065c195246159d48432ba0cb028ae065d194d400017c6fa678618b57052e8c26e0008df4cf0f0296e249d184dc002ebaebe1d105c8c3b2a480175d7c3a2b09187654900baf874571220eca9205f0e8ae245c195246159d4c032ba0cb028ae245d194d400046fa6787814b712ce8426e000b2cb2f0e882e5a1c5524005965e1d1584b438aa4802cbc3a2b8960715490178745712ce02a9230acea61d9410658145712ce82a6a0001c71c7c3a20b96875149000e38f8745612d0ea2920071f0e8ae2581d452403e1d15c4b3828a48c2b3a98765401960515c4b3a289a8009e79c2af25a1d490c5c04f3855e4ac3b1218b8270abc958726431718b60550f2c862ec2b01a87964355004f3855e2cc3b1218b8270abc598726431718b61450f2c862ec2b0a187964355013855e2943cb218b8c5b0a987264317615854c38b21aa8316c2a61d890c5d8561530ec286aa30ac2a61d950c558361530eca864600002f8df4cf0c314ae2a5d184dc0011be99e1e054dc293a309b8005d75d7c3a90b21876549002ebaf875360430eca920175f0ea6e0841d95240be1d4dc10b832a48c2b8a9306574196054dc10ba329a80008df4cf0f02a6e159d084dc00165965e1d48593438aa4800b2cbc3a9b026871549005978753704c0e2a9202f0ea6e099c05524615c549bb2820cb02a6e099d054d400038e38f8752164d0ea292001c71f0ea6c09a1d452400e3e1d4dc1303a8a4807c3a9b82670514918571526eca8032c0a9b826745135000db6d855c4b63a9218b806db0ab895c762431703615712b8e4c862e316e0a81e590c5d8570340f2c86aa006db0ab859c76243170361570b38e4c862e316e2881e590c5d8571420f2c86aa01b0ab852c796431718b71520e4c862ec2b8a907164355062dc5483b1218bb0ae2a41d850d54615c5483b2a18ab06e2a41d950c8c00011be99e1e054dc32ba109b8002cb2cbc3a90b628715490016597875360c50e2a9200b2f0ea6e1881c552405e1d4dc31380aa48c2b8a9736504196054dc313a0a9a800071c71f0ea42d8a1d45240038e3e1d4d83143a8a4801c7c3a9b86207514900f875370c4e0a29230ae2a5cd950065815370c4e8a26a00175d70ab8967c52431700bae15712af8c4862e05c2ae255f0990c5c62dc15384b218bb0ae069c2590d5400bae1570b2f8c4862e05c2ae165f0990c5c62dc51384b218bb0ae285c2590d5402e1570a4f92c862e316e2a5c0990c5d857152e02c86aa0c5b8a970624317615c54b830a1aa8c2b8a97065431560dc54b832a19180001c71c7c3a90b65872149000e38f875360cb0e42920071f0ea6e1941c852403e1d4dc32b810a48c3a9b8657421096054dc32ba109a8002cb2c2ae259d14b0c5c0165855c4aba31618b80b0ab8957426c31718b7054e92c062ec2b81a7496035500165855c2cba31618b80b0ab8597426c31718b7144e92c062ec2b8a174960355005855c293a4b618b8c5b8a974260317615c54ba0b01aa8316e2a5d1880c5d857152e8c206aa30ae2a5d1940c55837152e8ca06460001c71c2ae259d148f05c00e3855c4aba311e0b8070ab89574263c1718b7054e92c602ec2b81a74963055000e3855c2cba311e0b8070ab85974263c1718b7144e92c602ec2b8a174963055003855c293a4b1e0b8c5b8a974263017615c54ba0b182a8316e2a5d188c05d857152e8c260aa30ae2a5d194c055837152e8ca60460032ae259d148c0440015cedae58f95712ce8a46022000ae76d72c7cab8967452301100015cedae58f95712ce8a460220009db5cb1c172ea61d890c5c0036b96382de54c3b1218b80172c705b8a9c76243170058e0b7152f8c4862e01c16e2a5d18b0c5c02dc54ba311e0bb2ae259d148c04400015cedae58f95712ce8a460220009db5cb1c172ea61c990c5c0036b96382de54c393218b80172c705b8a9c72643170058e0b7152f84c862e01c16e2a5d09b0c5c02dc54ba131e0bb2ae259d148c0440004edae58f9416a50f2c862e001b5cb1f2ac14a1e590c5c00b963e55c2903cb218b802c7cab8527096431700f9570a4e92c062e32ae149d258c05d95712ce8a460220007df7dfcb2130a9876549003efbf965460330eca9201f7f2ca8c2461d95240fe595184b438aa48cb2a3096875149650590c3cb21aa8007df7f2e88c0661d952403efe5d11848c3b2a481fcba2309687154919744612d0ea292cab02187964355003efe5d49810c3b2a481fcba9302687154919752604d0ea292cab8210796435500fe5d49831438aa48cba93062875149655c10b84b21aa832ea4c1961c8525957042e92c06aa32ae085d258c15595712ce8a4602200002b9db5cb1f2ae259d148c0440013b6b96382e5d143cb218b8006d72c705bca287964317002e58e0b71458f2c862e00b1c16e289f2590c5c0382dc513a4b618b805b8a274963c17655c4b3a29180880009db5cb1f282d661c990c5c0036b963e5582cc393218b80172c7cab859072643170058f9570b2e04c862e01f2ae165d0980c5c655c2cba13180bb2ae259d148c0440009a69a7964271520eca92004d34f2ca8e0641d95240269e5951c4883b2a4813cb2a389607154919654712c0ea292ca0b29871643550009a69e5d11c0c83b2a4804d3cba238910765490279744712c0e2a9232e88e2581d45259560530e2c86aa004d3cba938210765490279752704c0e2a9232ea4e0981d45259570520e2c86aa013cba938620715491975270c40ea292cab82970164355065d49c328390a4b2ae0a5d0580d54655c14ba0b182ab2ae259d148c04400013b6b963e505acc3b1218b8006d72c7cab05987624317002e58f9570b20ec4862e00b1f2ae165c1890c5c03e55c2cba31018b8cab85974623017655c4b3a2918088000f3cf3f2c84e2a5c195240079e7e5951c0cb832a4803cfcb2a389170654901f9654712ce02a9232ca8e259c145259416530ec286aa000f3cfcba238197065490079f97447122e0ca9203f2e88e259c0552465d11c4b3828a4b2ac0a61d850d540079f97527042e0ca9203f2ea4e099c0552465d49c133828a4b2ae0a41d850d5401f975270c4e02a9232ea4e189c14525957052e0c286aa0cba93865702149655c14ba3081aa8cab82974613055655c4b3a29180880000c30c3ca3029b8657419000618794765210cae8320030f28eca60195d06401e51d94c3b2820c8ca3b2987654019650594c3b2a18a8000c30f2acca42195d0640061e55994c032ba0c803cab3298765041919566530eca8032cab0298765431500061e55c149832ba0c803cab8293765041919570526eca8032cab82907654315001e55c14b9b2820c8cab82973654019655c14b832a18a832ea4e195d08425957052e8ca062a32ae0a5d194c05595712ce8a460220008e38c2ea72195d084dc047185d4e42b3a109b8230ba9c852746137196a41152e8c26ecb2108a97465350047185d2e44b3a109b8230ba5c892746137196b41052e8c26ecb2a081974653501185d2e414ba309b8cb5a089274613765950448ba329a832d682259d084dd9654112ce82a6a32ca82259d144d59416330eca864600238c2d6b2259d084dc1185ad64493a309b8cba5082974613765d1040cba329a808c2d6b20a5d184dc65d284493a309bb2e882245d194d41974a112ce8426ecba2089674153519744112ce8a26acab01987654323004616a59152e8c26e32ea42149d184dd97521042e8ca6a0cba9085674213765d484133a0a9a8cba90826745135655c0c83b2a19180cba9086574213765d484313a0a9a8cba90862745135655c0cb832a191832ea42195d084d5957032e8ca064632ae065d194c08d95712ce8a4602200000ae76d72c7cab896745230110004edae58e0b96550f2c862e001b5cb1c16f0aa1e590c5c00b96382dc1563cb218b802c705b82a7c96431700e0b7054e92d862e016e0a9d258f05d95712ce8a46022000276d72c7ca0b9587264317000dae58f95612b0e4c862e005cb1f2ae2541c990c5c0163e55c4ab813218b807cab89574260317195712ae84c602ecab89674523011000269a69e590c1d483b2a480134d3cb2a8319076549009a7965507220eca9204f2caa0e581c5524659541cb03a8a4b282e4a1c590d5400269a7974506320eca920134f2e8a0e441d952409e5d141cb038aa48cba28396075149655849438b21aa80134f2ea60c841d952409e5d4c193038aa48cba98326075149655c49038b21aa804f2ea60d881c552465d4c1b103a8a4b2ae249c0590d541975306ca0e4292cab892741603551957124e82c60aacab8967452301100004edae58f94172b0ec4862e001b5cb1f2ac2561d890c5c00b963e55c4a83b1218b802c7cab8957062431700f95712ae8c4062e32ae255d188c05d95712ce8a460220003cf3cfcb2183a9706549001e79f96550632e0ca9200f3f2caa0e45c1952407e59541cb380aa48cb2a83967051496505c943b0a1aa8003cf3f2e8a0c65c1952401e7e5d141c8b832a480fcba2839670154919745072ce0a292cab09287614355001e7e5d4c190b832a480fcba9832670154919753064ce0a292cab89207614355007e5d4c1b1380aa48cba98362705149655c493830a1aa832ea60d95c08525957124e8c206aa32ae249d184c15595712ce8a46022000030c30f28c24ae195d064001861e51dc90432ba0c800c3ca3b92806574190079477250eca0832328ee4a1d9500659417250eca862a00030c3cab392086574190018795672500cae83200f2ace4a1d9410646559c943b2a00cb2ac24a1d950c540018795712460cae83200f2ae248dd941064655c491bb2a00cb2ae2481d950c54007957124e6ca083232ae249cd950065957124e0ca862a0cba98365742109655c493a32818a8cab89274653015655c4b3a2918088001f7df0ba98c6574213700fbe175318ace8426e07c2ea63149d184dc65a94054ba309bb2c8602a5d194d400fbe174b192ce8426e07c2e963249d184dc65ad4014ba309bb2caa0065d194d403e174b1852e8c26e32d6a0249d184dd96550122e8ca6a0cb5a80967421376595404b3a0a9a8cb2a80967451356505c8c3b2a1918007df0b5a8c9674213703e16b51924e8c26e32e9600a5d184dd97450032e8ca6a01f0b5a8c297461371974b0124e8c26ecba28091746535065d2c04b3a109bb2e8a0259d054d465d1404b3a289ab2ac2461d950c8c00f85a94654ba309b8cba9805274613765d4c010ba329a832ea60159d084dd9753004ce82a6a32ea60099d144d59571220eca8646032ea60195d084dd975300c4e82a6a32ea60189d144d5957122e0ca86460cba98065742135655c48ba3281918cab89174653023655c4b3a291808800009db5cb1f282e5a1d490c5c0036b963e5584b43a9218b80172c7cab896075243170058f95712ce0a4862e01f2ae259d1480c5c655c4b3a29180bb2ae259d148c04400079e79f96430f5260ca92003cf3f2caa1c64c1952401e7e59543c89832a480fcb2a8796301549196550f2c60a292ca0b968721435500079e7e5d1438c9832a4803cfcba2879130654901f97450f2c602a9232e8a1e58c1452595612d0e4286aa003cfcba9872130654901f97530e4c602a9232ea61c98c1452595712c0e4286aa00fcba98762301549197530ec460a292cab89670214355065d4c3b29810a4b2ae259d0840d54655c4b3a10982ab2ae259d148c044000061861e5184b5c12ba0c80030c3ca3b96082574190018794772d004ae83200f28ee5a1c941064651dcb4392a00cb282e5a1c950c54000618795672c104ae8320030f2ace5a0095d06401e559cb4392820c8cab3968725401965584b4392a18a80030f2ae258c095d06401e55c4b1b92820c8cab89637254019655c4b0392a18a800f2ae259cc941064655c4b3992a00cb2ae259c0950c54197530eca684212cab89674250315195712ce84a602acab89674523011000269a617530ecb88426e0134c2ea61d5b1084dc0985d4c3a962309b8cb5287a90461376590c3d482329a80134c2e961e5b1084dc0985d2c3c962309b8cb5a87290461376595438c82329a804c2e961ca71184dc65ad43c902309bb2caa1e441194d4196b50f2c08426ecb2a8796041535196550f2c08a26aca0b96871543230009a616b50f2d88426e04c2d6a1e4b1184dc65d2c39482309bb2e8a1c641194d402616b50e5388c26e32e961e481184dd97450f2208ca6a0cba5879604213765d143cb020a9a8cba2879604513565584b438aa19180130b5287a9c46137197530ea408c26ecba98721046535065d4c3ab02109bb2ea61c981054d465d4c39302289ab2ae2581c550c8c065d4c3b282109bb2ea61d881054d465d4c3b102289ab2ae259c0550c8c197530eca08426acab89674150323195712ce82a6046cab896745230110000061861e5184b5c293a0c80030c3ca3b96085274190018794772d00a4e83200f28ee5a1d481064651dcb43a9200cb282e5a1d490c54000618795672c10a4e8320030f2ace5a0149d06401e559cb43a9020c8cab3968752401965584b43a9218a80030f2ae258c149d06401e55c4b1ba9020c8cab89637524019655c4b03a9218a800f2ae259cd481064655c4b39a9200cb2ae259c1490c54197530eca864212cab89674520315195712ce8a4602acab896745230110001e79e17530eca98426e00f3c2ea61d593084dc0785d4c3a926309b8cb5287a94061376590c3d4a0329a800f3c2e961e593084dc0785d2c3c926309b8cb5a87294061376595438ca0329a803c2e961ca53184dc65ad43c920309bb2caa1e450194d4196b50f2c80426ecb2a8796401535196550f2c80a26aca0b968751432300079e16b50f2c98426e03c2d6a1e493184dc65d2c394a0309bb2e8a1c650194d401e16b50e5298c26e32e961e490184dd97450f2280ca6a0cba5879640213765d143cb200a9a8cba2879640513565584b43a8a191800f0b5287a94c6137197530ea480c26ecba98721406535065d4c3ab20109bb2ea61c990054d465d4c39320289ab2ae2581d450c8c065d4c3b2a0109bb2ea61d890054d465d4c3b120289ab2ae259c1450c8c197530eca80426acab89674510323195712ce8a26046cab896745230110000186185d4c3b2a190e3800c30ba987564321c700617530ea486c38e32d4a1ea50d841d96430f5286ca0a000c30ba587964321c7006174b0f2486c38e32d6a1ca50d841d96550e3286ca0a0030ba587294361c7196b50f2486c20ecb2a8791436505065ad43cb219083b2caa1e590c5414659543cb21a882b2c6a1e590d480c0006185ad43cb2190e38030b5a87924361c71974b0e5286c20ecba2871943650500185ad4394a1b0e38cba5879243610765d143c8a1b282832e961e590c841d97450f2c862a0a32e8a1e590d441597430f2c86a406000c2d4a1ea50d871c65d4c3a921b083b2ea61c850d9414197530eac86420ecba98726431505197530e4c86a20acba987164352030197530eca86420ecba98762431505197530ec486a20acba98761435203065d4c3b2a19082b2ea61d950c480c65d4c3b2a19081b2ae259d148c04400197530eca864202000]
def c12_0 : Holds (lvl 8 12 3 GE L13 L12_0 B12_0 = true) := ⟨by decide +kernel⟩
theorem g12_0 : AllGood 8 70781333153792 15 12 L12_0 :=
  lvl_sound (by decide) geq g13 L12_0 B12_0 c12_0.out
noncomputable def B12_1 : List Nat := [0x37d73d1635a8ca05f5cf458d6a32805f5cf458d6a32817d73d1635a8ca005f5cf458d6a32817d73d1635a8ca017d73d1635a8ca04edaec597342a80daec597522a82f25974c2a925974a2c80daec595722a82f25956c2a925956a2c82f45936c2a945936a2c9458d6a328005f5cf458d6a32817d73d1635a8ca017d73d1635a8ca04edaec597342a80daec597522a82f25974c2a925974a2c80daec595722a82f25956c2a925956a2c82f45936c2a945936a2c9458d6a328017d73d1635a8ca04edaec597342a80daec597522a82f25974c2a925974a2c80daec595722a82f25956c2a925956a2c82f45936c2a945936a2c9458d6a32804edaec597342a80daec597522a82f25974c2a925974a2c80daec595722a82f25956c2a925956a2c82f45936c2a945936a2c9458d6a3281450d6a32d144da8b345136c2ab165cd0aa049455a8b325156c2ab165d48aa0c515722ac965d30aa4965d28b204945d28b325174c2ab1655c8aa0c517522ac9655b0aa49655a8b20c517342ad164db0aa5164da8b251635a8ca0005f5cf458d6a32817d73d1635a8ca017d73d1635a8ca04edaec597342a80daec597522a82f25974c2a925974a2c80daec595722a82f25956c2a925956a2c82f45936c2a945936a2c9458d6a328017d73d1635a8ca04edaec597342a80daec597522a82f25974c2a925974a2c80daec595722a82f25956c2a925956a2c82f45936c2a945936a2c9458d6a32804edaec597342a80daec597522a82f25974c2a925974a2c80daec595722a82f25956c2a925956a2c82f45936c2a945936a2c9458d6a328144ed6a32d13cda8b344f36c2ab165cd0aa0493d5a8b324f56c2ab165d48aa0c4f5722ac965d30aa4965d28b20493dd28b324f74c2ab1655c8aa0c4f7522ac9655b0aa49655a8b20c4f7342ad164db0aa5164da8b251635a8ca0017d73d1635a8ca04edaec597342a80daec597522a82f25974c2a925974a2c80daec595722a82f25956c2a925956a2c82f45936c2a945936a2c9458d6a32804edaec597342a80daec597522a82f25974c2a925974a2c80daec595722a82f25956c2a925956a2c82f45936c2a945936a2c9458d6a3281448d6a32d124da8b344936c2ab165cd0aa049255a8b324956c2ab165d48aa0c495722ac965d30aa4965d28b204925d28b324974c2ab1655c8aa0c497522ac9655b0aa49655a8b20c497342ad164db0aa5164da8b251635a8ca004edaec597342a80daec597522a82f25974c2a925974a2c80daec595722a82f25956c2a925956a2c82f45936c2a945936a2c9458d6a3281446d6a32d11cda8b344736c2ab165cd0aa0491d5a8b324756c2ab165d48aa0c475722ac965d30aa4965d28b20491dd28b324774c2ab1655c8aa0c477522ac9655b0aa49655a8b20c477342ad164db0aa5164da8b251635a8ca01440d6a32d104da8b344136c2ab165cd0aa049055a8b324156c2ab165d48aa0c415722ac965d30aa4965d28b204905d28b324174c2ab1655c8aa0c417522ac9655b0aa49655a8b20c417342ad164db0aa5164da8b251635a8ca0565c4b3a291808800,0xdf78f5cf4578ac3280178f5cf4578ac3280573b723974a4c817df7c8e5d293205f7c95e2d0b217d15e2c8b2515e2b0ca00178f5cf4578ac3280573b723974a4c817df7c8e5d293205f7c95e2d0b217d15e2c8b2515e2b0ca00573b723974a4c817df7c8e5d293205f7c95e2d0b217d15e2c8b2515e2b0ca017df7d1635a8ca05f7df458d6a3281450d6a32d144da8b32578b42c849455a8b34578b22c94578ac32800178f5cf4578ac3280573b723974a4c817df7c8e5d293205f7c95e2d0b217d15e2c8b2515e2b0ca00573b723974a4c817df7c8e5d293205f7c95e2d0b217d15e2c8b2515e2b0ca017df7d1635a8ca05f7df458d6a328144ed6a32d13cda8b32578b42c8493d5a8b34578b22c94578ac32800573b723974a4c817df7c8e5d293205f7c95e2d0b217d15e2c8b2515e2b0ca017df7d1635a8ca05f7df458d6a3281448d6a32d124da8b32578b42c849255a8b34578b22c94578ac328017df7d1635a8ca05f7df458d6a3281446d6a32d11cda8b32578b42c8491d5a8b34578b22c94578ac32805f7df23974a4c817df25956a2c85f45936a2c9458d6a328159712ce8a460222cb8a974653015179530eca864206000]
def c12_1 : Holds (lvl 8 12 3 GE L13 L12_1 B12_1 = true) := ⟨by decide +kernel⟩
theorem g12_1 : AllGood 8 70781333153792 15 12 L12_1 :=
  lvl_sound (by decide) geq g13 L12_1 B12_1 c12_1.out
noncomputable def B12_2 : List Nat := [0x6b9db91cba25640ae76e472e895900b1eb2a09c651400ae76e472e895900b1eb2a09c651402fae7a5c6b21940802b143760e8ad01d8392b40768af15865020e86d01d8391b407686f158a508ba094374a42b19450a8271945000ae76e472e895900b1eb2a09c651402fae7a5c6b21940802b173460e8adc118392b70468af15865020e86dc118391b704686f158a508ba097344a42b19450a8271945002fae7a5c6b21940802b17436128adc0d8492b70368af15865021286dc0d8491b703686f158a508ba097434a42b19450a827194500befbe472e895902fbe572ac8590be9726c8592971ac86502fbefa2bc561940befa5cb261942961ac865290ac65142a09c65140a586b21969626c85995cab21642562ac859a5c9b2164a5c6b2194000ae76e472e895900b1eb2a09c651402fae7a5c6b21940702b18345ce8ae0117392b80468af1586501ce86e0117391b804686f158a507ba098344a42b19450a8271945002fae7a5c6b21940702b18435d28ae00d7492b80368af1586501d286e00d7491b803686f158a507ba098434a42b19450a827194500befbe472e895902fbe572ac8590be9726c8592971ac86502fbefa2bc561940befa5cb26194295dac865290ac65142a09c65140a576b219695e6c85995cab2164255eac859a5c9b2164a5c6b2194002fae7a5c6b21940402b187351e8ae00d4792b80368af15865011e86e00d4791b803686f158a504ba098734a42b19450a827194500befbe472e895902fbe572ac8590be9726c8592971ac86502fbefa2bc561940befa5cb261942951ac865290ac65142a09c65140a546b21969526c85995cab21642552ac859a5c9b2164a5c6b219400befbe472e895902fbe572ac8590be9726c8592971ac86502fbefa2bc561940befa5cb26194294dac865290ac65142a09c65140a536b219694e6c85995cab2164254eac859a5c9b2164a5c6b21940030c361bca295400c361cba29540391cba265491cba25640a2b6501968ae5405995cab216424ae94059a5c9b2164a5c6b21940bcb2e2a5d194c054165c54ba32818a8f2a6e195d08424179530eca86420a000,0x35cedaf237944ac80573b6bc8de512b2015cf4d8b643280573b6bc8de512b2015cf4d8b643280186187237944ac802e5a8e504b12045d04a1bb52eb642ccd62d90b2134eb642cd4e2d90b25362d90ca00573b6bc8de512b2015cf4d8b643280186187237944ac802e5a8e504b12045d04b9a31740ce68cd62d90b211720ce68d4e2d90b25362d90ca00186187237944ac802e5a8e504b12045d04ba1b1740ce86cd62d90b211720ce86d4e2d90b25362d90ca0061877c8de512b2017de4b9412c285ea59412c28a39412c480187358b642c807538b642c94d8b643285342d90cb530b642ccd62d90b21350b642cd4e2d90b25362d90ca000573b6bc8de512b2015cf4d8b643280186187237944ac802e5a8e504b1203dd04c1a2f740d068cd62d90b20f720d068d4e2d90b25362d90ca00186187237944ac802e5a8e504b1203dd04c21af740d086cd62d90b20f720d086d4e2d90b25362d90ca0061877c8de512b2017de4b9412c285ea59412c28a39412c480187358b642c807538b642c94d8b64328533ad90cb52eb642ccd62d90b2134eb642cd4e2d90b25362d90ca000186187237944ac802e5a8e504b12025d04c39a9740d0e6cd62d90b209720d0e6d4e2d90b25362d90ca0061877c8de512b2017de4b9412c285ea59412c28a39412c480187358b642c807538b642c94d8b643285322d90cb528b642ccd62d90b21348b642cd4e2d90b25362d90ca00061877c8de512b2017de4b9412c285ea59412c28a39412c480187358b642c807538b642c94d8b64328531ad90cb526b642ccd62d90b21346b642cd4e2d90b25362d90ca001861c8de512b20061d0de492b201d0de312ca48e5d12b3237944ac802b584d092ad61344292e504b0a04d6134a2a96504b0a28e504b12050dab104b436b240ccd62d90b21236b440cd4e2d90b25362d90ca179530eca86420e000]
def c12_2 : Holds (lvl 8 12 3 GE L13 L12_2 B12_2 = true) := ⟨by decide +kernel⟩
theorem g12_2 : AllGood 8 70781333153792 15 12 L12_2 :=
  lvl_sound (by decide) geq g13 L12_2 B12_2 c12_2.out
noncomputable def B12_3 : List Nat := [0xdf5cedc8e5d2932015cedc8e5d293200f5cf4578ac328015cedc8e5d29320573b723974a4c80573b723974a4c8038e3c8e5d29320513b5a8cb44f36a2cc95e2d0b2124f56a2cd15e2c8b2515e2b0ca0015cedc8e5d29320573b723974a4c80573b723974a4c8038e3c8e5d2932051235a8cb44936a2cc95e2d0b2124956a2cd15e2c8b2515e2b0ca005f5cf458d6a32817df7c8e5d293205f7c9655a8b217d164da8b251635a8ca017df7c8e5d293205f7c9655a8b217d164da8b251635a8ca00e38f25974a2c817df25956a2c85f45936a2c9458d6a3281450d6a32d144da8b32578b42c849455a8b34578b22c94578ac3280015cedc8e5d29320573b723974a4c80573b723974a4c8038e3c8e5d2932051235a8cb44936a2cc95e2d0b2124956a2cd15e2c8b2515e2b0ca005f5cf458d6a32817df7c8e5d293205f7c9655a8b217d164da8b251635a8ca017df7c8e5d293205f7c9655a8b217d164da8b251635a8ca00e38f25974a2c817df25956a2c85f45936a2c9458d6a328144ed6a32d13cda8b32578b42c8493d5a8b34578b22c94578ac328005f5cf458d6a32817df7c8e5d293205f7c9655a8b217d164da8b251635a8ca017df7c8e5d293205f7c9655a8b217d164da8b251635a8ca00e38f25974a2c817df25956a2c85f45936a2c9458d6a3281448d6a32d124da8b32578b42c849255a8b34578b22c94578ac328017df7c9655a8b217d164da8b251635a8ca05f7dec397344a817dec397524a85f23974c4a923974a4c814566ac32d159ac8b325956a2c84959ad0b345936a2c9458d6a32805f7dec397344a817dec397524a85f23974c4a923974a4c814560ac32d1582c8b325956a2c849582d0b345936a2c9458d6a328159712ce8a460225cb8a974623017159712ce8a4602a000,0x1ae76e472e895902fae7a5c6b219403cf3e472e895902b9e971ac865000c30e472e895902b9e971ac86500df05208137c24810695dac865290ac65142a09c6514002fae7a5c6b219403cf3e472e895902b9e971ac865000c30e472e895902b9e971ac86500d305e08134c278106951ac865290ac65142a09c651400beb9e971ac86500a824d945290a365149828e54591cba256402a0936514a428d945a5c6b219400a8e41945293a0651498e8254591cba256402a3906514a4e81945a5c6b21940381c27404f0609d012961ac865a589b2166572ac8590958ab21669726c8592971ac8650002fae7a5c6b219403cf3e472e895902b9e971ac865000c30e472e895902b9e971ac86500d3061c8134c287106951ac865290ac65142a09c651400beb9e971ac86500a824d945290a365149828e54591cba256402a0936514a428d945a5c6b219400a8e41945293a0651498e8254591cba256402a3906514a4e81945a5c6b21940371c28404f05ca101295dac865a579b2166572ac8590957ab21669726c8592971ac865000beb9e971ac86500a824d945290a365149828e54591cba256402a0936514a428d945a5c6b219400a8e41945293a0651498e8254591cba256402a3906514a4e81945a5c6b21940341c28704f050a1c12951ac865a549b2166572ac8590954ab21669726c8592971ac865002fbef91cba256402a3906514a4e81945a5c6b219402a0936514a428d945260a39516472e895900a824d945290a36516971ac865002a3906514a4e81945263a09516472e895900a8e41945293a06516971ac86502b2e259d148c04478502e80878304e80979530eca864212000,0x6baeb7ac08b3440aeb5ac19b6242b6ac19b5246ac19b254083b1a40760ec69c1173bca80441cec6a01183bca704483bca4074092b0a51664ac2985562bca915418ac2a45592bca615492bca51642e4da14a9b936752a60ef2901d08df83bca4074256f2984924af2985524af2945900,0x679e7bde0f02ad10062b0a915596c2a4495ac19b62415ac2a4496ac19b5246ac19b25401e76e4af294590212c68c1d9db92bca5164021ec68c119db92bca5164078bca30441e2c68c119db92bca5164087bca304484bca307401e76e4af294590212c68c1d9db92bca5164021ec68c119db92bca5164078bca03441e2c68c119db92bca5164087bca034484bca0374079db92bca5164084b1a307610e42e9dab89752664af294590087b1a30461ce42e9187360ba464af2945901e2f28c11078b1a3045e0e42e9178360ba464af29459021ef28c11212f28c1d00,0x60e6e901d839ba7046778ac3b04478bc0a3440739ba8046787ac3b04487bc0a3442784ac3b07484bc0a37470ac3b84408df4dc2b0ee11003be37e12b0ec1d000fae37e0f2e901d0062ab39155a680ac55628ba915589eea45583ab4c074002f91cab625496ac2b15496bc1a2542f91cab526495ac2b16495bc1a26461ac2b9540]
def c12_3 : Holds (lvl 8 12 3 GE L13 L12_3 B12_3 = true) := ⟨by decide +kernel⟩
theorem g12_3 : AllGood 8 70781333153792 15 12 L12_3 :=
  lvl_sound (by decide) geq g13 L12_3 B12_3 c12_3.out
noncomputable def B12_4 : List Nat := [0x60e6e901d9e7839ba70465612d8858a90673462a415cd169ac2b1540027849ba7036560ed8858a90674362a415d0d69ac2b15400482ca073409e7739ba804655d2d8857a9068345ea4160d169ac2b1540027749ba803655ced8857a9068435ea41610d69ac2b15400472ca083426904d94984bc0a37483bc0a47408df4e0ef0291d0237e032ad0dd0032cb2e12acf01d004cf4ac028734069a02b1558a2ea455627ba9156032ad0dd000bac96bc1a25491cab625496ac2b1540bac95bc1a26491cab526495ac2b16461ac2b9540,0x6126e80dd879ba0346773acb804478bca03440789ba0346783acb704487bca03442783acb407484bca037473acb084408df4dceb2c21100f62b9a015637e0eb2d01d0018ae680558df83acb4074062b9a01558acea455698ab1255a5eac49583acb4074002f96cab125492bca615496bca12542f95cab126492bca516495bca126462bca19540,0x610e42e9d87390ba46778bca304478bca0344078390ba46787bca304487bca03442784bca307484bca0374bde0f02ad11e2f28c111e2f280d100beb8df843c0ba7401a6ce885569b0a215637cf09061c1001a6ce885569b0a215637cf050a1c10025c096314970e580569281ba55a49c6e953c2418704002f962c1ab5496bca215496bca12542f952c1ab6495bca216495bca126461acb2955a4b06ad51a6f288551a6f2849500,0x6126e80dda584b6296d60e9865bebaee5f215a90232e38d8af2a455001e38d8b2ea455024a2e9459928ba61558aae70550000a574b6296d5ce9865bebaee631d5a901f2df7d8af2a455001df7d8b2ea4550249ee9459927ba61558aae70550002783acb407484bca037483acb04740628ba915589eea45562ab491560eb2c11d02f91cab625492bca615491acb62542f91cab526492bca516491acb526461ac2b9540,0x64a2dd459928b76156126e8c1d61cab925409e7381cb470427782ca3044782ca034409a714652673cf3d8b2ea45500f3d872ae495092a3751664a8dd85562cba9154000c30d8b2ea4550030d872ae495091572b066459cac1562cba915400e072dd010273cf3d8b2ea45500f3d872ae495092a3451664a8d185562cba9154000c30d8b2ea4550030d872ae495091542b0664590ac1562cba915400e072d1c109b3206515e0b28c111e0b280d1008df4cf782ca0344018a2ea4557d378320ca44018a2ea45569a32b155a680ac5538714cb0402f91acb625492cba615491cab62542f91acb526492cba516491cab526461ac2b9540,0x6126e8c1d9d33cf2d6b052589008b94670361e46d00d849b57036560e9849564ca912400130c30d6b052589008b94673060de52c41849b57306126c9cc1564ca912400381cb470409d33cf2d6b052589007b9468035e246d00d749b5803655ce9849564ca912400130c30d6b052589007b9468305ce252c41749b58305d26ca0c1564ca912400371cb48040ee5061c183ac4b07480ac4b3740be37e032acd1d0071c780cab34740bcf0cef1061c1006a8179255a6128495846b5703611ad5cc1371cb840401a5d28495746b58035d1ad60c1371cb8404084cba30740071c780cab34740bcf0cef1061c1006a8179525966069096583a912611ac9cc1371cb840401965c69096573a9125d1aca0c1371cb8404084cba30740564ca19241592ea44991cab526495bc1a26492bc1a5640,0x6126e80dd8d74c75640c921402562e84995d31d59032485002562e84993cb1c98c3254500958ba12661e568c113e38c98c32545002e781a79304498c32545025a0ed44981b79403498c2714508d590324850560d248134c2781042630c951400007d74c75640c92140255ee84995d31d5903248500255ee84993cb1c98c3254500957ba1265e2568c113df7c98c32545002e771a89304498c325450259ced44971b89403498c2714507d59032485055cd248134c2871042630c95140001383acb047484cba037483cab047406d74c75940c62140174c75940c621404e0eb2c11d0211ae80dd5d31d65031885005d31d6503188502132e80dd0211ae80dd3cb1ca4c31945003cb1ca4c31945020f2ac11d0846ba03761d968c113e38ca4c31945002db81a763044a4c3194501a60ed44981b7640349830e54508d650318850560d188134c2781042930c6514001e1968c113df7ca4c31945002db71a863044a4c3194501a5ced44971b8640349830e54507d65031885055cd188134c2871042930c65140084cba0374015ac2a44995bca126492acb156495cba126492cab15640]
def c12_4 : Holds (lvl 8 12 3 GE L13 L12_4 B12_4 = true) := ⟨by decide +kernel⟩
theorem g12_4 : AllGood 8 70781333153792 15 12 L12_4 :=
  lvl_sound (by decide) geq g13 L12_4 B12_4 c12_4.out
noncomputable def B12_5 : List Nat := [0x5f6d76a1c9475407d33de17280d1006d72da532849500ec9061c12b3509614acd825456a1c94754007db5da87251d500ec9061c13b2718405e981721100acd425852b3609515a9c5325503b2418704acd425852b3609515a87251d50003cb1cad7240c501a49069d578350a645e0d829516a1c9475400a5816cc529635b014ec907201069241a755a49c69157a605c84400e1c52c8138724b104acd4324507a6058345a9c524956a7249154ad7240c50078350a645e0d829516a714c9540f2c72b5c9031403c3381cb740402c7290cb65140ad5a40c53b4781204ed1e08412b5c90314002c7290cb56140ad9640c53b4781204ed1e08412b5c9031401a9c5325503c3381cb47041e98172110ad5a40c53b7481204edd208412b5c9031407a0c865440ad9640c53b7481204edd208412b5c9031407a0c856446a1c94754000,0x678df83ca9407408df80c9a437408d380c9b734421c6e8d017e032690dd21f2e8d01002cb2cb49c02873400b2cb79c05843409cf95847c2340035e1f2e8d010849a3b0743876ba34060f2a501d03dd172600d21f2e8d0100032e132acdc104c38e1ef28d010133d2700a1cd0879b3a045d16a600dc415b932400876ba340430c36e0f2e5c110080c9a437420daa501d839a540760dae5c119584762371c6e8d010087cba3404009cb2cb49c02873402cb79c0584340f95847c2340275df83ca940740954b36125e06e8d01871ba34060f2a501d00272d383cb970440927a3615538e0f2e5c110481ab3705d16a600dc465b932400871ba340612a6dcc17815a4304b1e5611f08d20f2e5c11020f2a501d087cba34040158ee68499d33d2700a1cd009cb3de701610d00f9de701610d0472b980365611f08d000d787cba3404035e1f2e8d010839a540761268ec1d83ca9407401f0e5196e0c987cba340407485092360e6c9c1183ca94074083ba940751cae600d79c05843421268ec1dc27a96154000cb84cab3704032e132acdc10839b2704568e5c58983ca940740130e5d8aa0d587bca340404782095360e69501d83cb97044083ab97045d16a600dc54b3612421e6ce811c54b961240030c383ca9407408475092361f2e8d01074a5893061296dcc14598270360f2e5c11020e69501d87cba34040438b792060eadd0817298540360f2a501d020e6c9c1187cba3404212a6dcc1c50ba6214c29a5b164000,0x5b5cf3de172810d007d3809cb374407d73e9d8670d5020e6e901d83c9a04740876b93046d1866009b0c941626d18670090186516c0994a57b2660e72901d080c9b37440b54096126d90268499df4e787cb9304400f0ef785ca40340839ba40760e6e9c119d1caf20c11e172810d0002d5025849a17c39656a4c5f195299ce70550289ce58551c783c9a0474209cd2c417851a4036132a40dd00a2739615633c30d1ef0a0c11e172900d00b46198026787cb9304484ca903740a6739c1540b14c09626e40531892d902704900,0x65eca29598395a407430e9eda31650876b903461dae810d8392b70461286dc0dc2734510400094a57b2668e55ec5987bca04342ce49285984acb0734839cb07440beb9eadd631a502d61298a5a58b76296da0e706902d61298a5a58b76196da12b0a50b584a629533c3be12b2dc0d00b684ac294b6839c1a402962dd8a5a58b761969a1ef1650a58b76295f3c3ae12b2dc0d00a687bc594b6839c1a40a58b76195f4c39e0e72dc1100a687bc594b684ac2940dc6ea101472b983069a1ef1650745a98306da12b0a52da0e70690beb9f09cd14410212ea40ddc19762054212ea40ddc1a762054c29a6015421eea40d1c1b465024c59b60124c5ab60214000,0x678df84cb9037408cf80cba473408df83c9b0474237e132e40dd01a468ae15a580b61361f2ad00d002c71c342837c10400b7d378c2930440071c784cb9037402c34d0a0df04100de86e1013a748c10401b3cf709c2834407e0f26c11d07cb4de30a4c11020e6ad01d84cb9037403c70ce9d230410212ea5c0d87cab4034211ae40dd876ab403638db3a748c10407392c804406cf7db42837c104021f2ad00d2132e40dd0002c71c342837c10400b7d378c2930440071c784cb9037402c34d0a0df04100de86e1013a748c1040173cf709c2834407e0f26c11d07cb4de30a4c11020e6ad01d84cb9037403c70ce9d230410212ea5c0d87cab40342116e40dd875ab403638d73a748c10407392c804405cf7d742837c104021f2ad00d2132e40dd000b69c12ba546bc19a255a686f0950619c2ba55aa4af0550691c2ab55ac4ab2551ac86729500]
def c12_5 : Holds (lvl 8 12 3 GE L13 L12_5 B12_5 = true) := ⟨by decide +kernel⟩
theorem g12_5 : AllGood 8 70781333153792 15 12 L12_5 :=
  lvl_sound (by decide) geq g13 L12_5 B12_5 c12_5.out
noncomputable def B12_6 : List Nat := [0x676d72e301373ac089440946b57385f5da860b2550739a8b045e702a0d1003df6ecd8a300501c90eac41b23c08616e008f18500f9cf8e5d970d21003b4a71204b3cb9765c348407a839c044078c0b94340bebb273a610533ef975ca8344002d4c21885b2836a0158a62b05502d4c21885946b57385ce6a2c119a387c5440b53086215aa067095018a2d68056c30d379c0a8344001cf7b948c0342cd8a1c05857396145ea0e701100b08c36216ca0db0050a1946205473dee52300d0186722895035c39765c34840b3628701655cd1861457098135ee52300d1ea0e7011006a819c2542d8c2308500,0x19efbcf7890ac34401b5c70c30c331a7698b452c0b000b36418c281684b0e06b8461d4a2f3075808804f3bc061cd220ddf5032588c85a0acb982f407390880f01274c8da12c381b5250388c85a12c381af46119288059c09382a386b6d2580280eb72c1842859602c39b6af01846801c61875304982c83c64d182204bb4501a2bbcc1d602212d43598ab256d8028058162c39b6e4b180680f0169446b65d40c9623201eb8eac17384280ed413068d448a6132059062bc1b700af846851cb3c1227ae3ab05ce10a00e738150885b20ad41934983304c80e78797530eca86421616e58308502a245309907a039c8442e140b1cd00,0x676d34cf2c70f0d849015000133e6915ec415efc367850440006d74c30c3c3698504400c3c2498516403c16429054c14369054001cea62c110c35ebc7659834401582e68853cfc1476509403c41795304c36957044c389750440009e79d79e78e3c361240540001b2e5d96ac055efc24a8516400b279861a6cea6101d941b5730656e81885c6734a28400289e62c591c75dfc8954a26401506e5cc12cbc1a46509403c59a06214c2495a164c2a98516400bc35db6895ab217105e54c100075d3475b9830716681885005d7c4a16709423c4a765094c57a4619402d9cd28a16a358b12596aca405c3a984074047258b03515ece441c279861a4070f12859c25053692b01709262859052493b1070da61c11319cd28a100f161da41131629245932255289931d9660d100002c71c71c3c56b2901400030c30c3c54b39104005c70c30f0d84901500f152ce441315aca405000033eb5c7c57b491040074ab983066015e9915c7c57b3910405e7c42b57034189262855c49b57304002a06d9cc93c75cfaf092614590002c35cb7f0da61411001778093a6443c42b85034094a1670547c58b36124793b4a10710ae140d3162cd849000a3764b286ce049c2974ab8903619ed288da58b36127161da41100032d34f15ece441000eb4f162cd8490289261459c7258b03400c30f1d9660d10255e91841c3764b2842962da449c42b87034c48b75034c3894b07400072df5c3c5ab6901400a67b982165c56a1195c3c5ab2901405e7c5ba3612414da61c11c5ab9621400936785046492a1459a279b61860ea6d01dc3a1270b402ce849c2168954a214a295acc5c3a9b40740476598304e1d52c81c279b61a4030f0e849c2d0857b46237106e5cc100f16aca405315ece441315ed2441084ab65327182e6885312859c25316ada405000836a4b276ca00e85da67b89125d0ae140d84ab673271629245900073db6f16aca405007c76f10ae140d01cda61411ca358b12401c71f2255289901d52ce441c8a56b3241d2e6140dc63b8a124c6ba85124c2896b1a4024d84901565a8143243c4ab8907407c67b891a4357b4210712ae241d319ee2469003c73f12ae241d01161da40dc2798b1a40d5ed2441c67b982a4c27b861a402c32f19ee24690196292449c3a98b074096ada405c4ab98374c3ab84074115e4d841c37a082b4c3a1782b4c37a4b284c3a67b284000,0x533c30ef002c71ef02f9ec7116825007c75e982e70850072e582eb1450657a98216fb50a9c214006c34e9c6e70c10033e5c6eb1010746a98306fb41a9c30402861dac25aeba60b98216582eb145009e7960ba8516982e708502871dac2500780936544f7df0ed06a70c1000b6db1ed42a708500681a57325b1ed42a708501f0ed06a70c10be5d6da805b50a9c214000b5c37ed06a70c1001d7a60b9c2142942e5885976b5a016982e7085001cb960bac5142542ad885975b6a016582eb145025d6da805b41a97306d42a7085000f4c76ed42a7085000d3a71b9c3042906e5cc1967b4a1069c6e70c1000cf971bac4042506adcc1964b7a1065c6eb10102592de841b50a96216d06a70c100581b6432571e982e70850130e9c6e70c10ae51a96c05a60b9c21402506adcc1957a4b1065c6eb1010957a4b106942e5885a71b9c3042942e5885957a4b1069c6e70c1002542ad885946a5b016582eb1450946a5b016906e5cc1a60b9c2142906e5cc1946a5b016982e708500941ab7306542ad885c5734628428da4ac05960bac514a3692b016582eb1450a2793b1065c6eb101315cd18a10000]
def c12_6 : Holds (lvl 8 12 3 GE L13 L12_6 B12_6 = true) := ⟨by decide +kernel⟩
theorem g12_6 : AllGood 8 70781333153792 15 12 L12_6 :=
  lvl_sound (by decide) geq g13 L12_6 B12_6 c12_6.out
theorem g12 : AllGood 8 70781333153792 15 12 L12 := allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (g12_0) g12_1) g12_2) g12_3) g12_4) g12_5) g12_6
noncomputable def B11_0 : List Nat := [0x35cedae58f7530eca8642018002b9db5cb1eea61d950c840300015cedae58f7530eca8642018002b9db5cb1eea61d950c84030000573b6b963dd4c3b2a190806000ae76d72c7ba98765432100c000573b6b963dd4c3b2a1908060006d72c7b2130a9876543400b963d95180cc3b2a1a00b1eca8c2461d950d00f654612d0e2a868b2a30968751435634612d0ea4858005cb1ee88c0661d950d0058f74461230eca86807ba2309687154345d1184b43a8a1aba13096875242c0058f75260430eca86807ba9302687154345d4981343a8a1aba93016875242c00f75260c50e2a868ba93062875143575260c30ea48582ea4c1961c850d5d49832c3892162ea4c1961c850b5d4c3b2a19080600002b9db5cb1eea61d950c8403000573b6b963dd4c3b2a1908060002b9db5cb1eea61d950c8403000269963d909c5483b2a1a004cb1eca8e0641d950d0058f65471220eca86807b2a389607154345951c4b03a8a1ab1a3896075242c002658f74470320eca86802c7ba23891076543403dd11c4b038aa1a2e88e2581d450d5d09c4b03a9216002c7ba93821076543403dd49c13038aa1a2ea4e0981d450d5d49c0b03a9216007ba9386207154345d49c3103a8a1aba93861075242c175270ca0e4286aea4e1941c490b175270ca0e4285aea61d950c84030000573b6b963dd4c3b2a1908060003cf2c7b2138a97065434007963d951c0cb832a1a00b1eca8e245c1950d00f654712ce02a868b2a38967051435634712ce0a4858003cb1ee88e065c1950d0058f7447122e0ca86807ba2389670154345d11c4b3828a1aba13896705242c0058f7527042e0ca86807ba9382670154345d49c133828a1aba93816705242c00f75270c4e02a868ba93862705143575270c2e0a48582ea4e195c0850d5d49c32b8092162ea4e195c0850b5d4c3b2a190806000030c30ec84e2a5d1940d00061876547032e8ca06800c3b2a3891746503401d951c4b3a0a81a2ca8e259d1440d58d1c4b3a2901600030c3ba2381974650340061dd11c48ba3281a00ee88e259d0540d1744712ce8a206ae84e259d1480b00061dd49c10ba3281a00eea4e099d0540d1752704ce8a206aea4e059d1480b001dd49c313a0a81a2ea4e189d1440d5d49c30ba290160ba93865742103575270cae824058ba93865742102d7530eca864201800238e30a9b86574213240471854dc2b3a1099208c2a6e149d184c916a41152e8c264ac8422a5d194c700471852dc4b3a1099208c296e249d184c916b41052e8c264aca82065d194c7011852dc14ba309922d682249d184c95950448ba3298e0b5a08967421325654112ce82a638b2a0896745131d634112ce8a4628008e305ab89674213241182d5c493a309922e9420a5d184c95d1040cba3298e02305ab82974613245d284493a30992ba20891746531c174a112ce84264ae882259d054c71744112ce8a263ae842259d148c500460a57152e8c2648ba9085274613257521042e8ca6382ea42159d084c95d484133a0a98e2ea42099d144c75d4840b3a2918a02ea42195d084c95d484313a0a98e2ea42189d144c75d48430ba2918a0ba90865742131d75210cae824628ba9086574213157530eca864201800002b9db5cb1eea61d950c8403000573b6b963dd4c3b2a1908060002b9db5cb1eea61d950c8403000269963d90c1d483b2a1a004cb1ecaa0c641d950d0058f65507220eca86807b2a8396071543459541cb03a8a1ab1a8396075242c002658f74506320eca86802c7ba28391076543403dd141cb038aa1a2e8a0e581d450d5d0c1cb03a9216002c7ba98321076543403dd4c193038aa1a2ea60c981d450d5d4c18b03a9216007ba9836207154345d4c1b103a8a1aba98361075242c175306ca0e4286aea60d941c490b175306ca0e4285aea61d950c84030000573b6b963dd4c3b2a1908060003cf2c7b2183a97065434007963d95418cb832a1a00b1ecaa0e45c1950d00f655072ce02a868b2a83967051435635072ce0a4858003cb1ee8a0c65c1950d0058f7450722e0ca86807ba2839670154345d141cb3828a1aba18396705242c0058f7530642e0ca86807ba9832670154345d4c1933828a1aba98316705242c00f75306c4e02a868ba98362705143575306c2e0a48582ea60d95c0850d5d4c1b2b8092162ea60d95c0850b5d4c3b2a190806000030c30ec860ea5d1940d00061876550632e8ca06800c3b2a8391746503401d9541cb3a0a81a2caa0e59d1440d58d41cb3a2901600030c3ba2831974650340061dd141c8ba3281a00ee8a0e59d0540d1745072ce8a206ae860e59d1480b00061dd4c190ba3281a00eea60c99d0540d1753064ce8a206aea60c59d1480b001dd4c1b13a0a81a2ea60d89d1440d5d4c1b0ba290160ba98365742103575306cae824058ba98365742102d7530eca8642018001f7df0a98b65742132403ef854c5ab3a1099207c2a62d49d184c916a50152e8c264ac8602a5d194c7003ef852c5cb3a1099207c2962e49d184c916b50052e8c264acaa0065d194c700f852c594ba309922d6a0249d184c95954048ba3298e0b5a80967421325655012ce82a638b2a8096745131d635012ce8a4628007df05a8b9674213240f82d45c93a309922e9600a5d184c95d1400cba3298e01f05a8b2974613245d2c0493a30992ba28091746531c174b012ce84264ae8a0259d054c71745012ce8a263ae860259d148c5003e0a51752e8c2648ba9805274613257530042e8ca6382ea60159d084c95d4c0133a0a98e2ea60099d144c75d4c00b3a2918a02ea60195d084c95d4c0313a0a98e2ea60189d144c75d4c030ba2918a0ba98065742131d75300cae824628ba9806574213157530eca86420180000ae76d72c7ba98765432100c00079e58f6430f5260ca86800f2c7b2a871930654340163d9543c89832a1a01ecaa1e58c0550d16550f2c60a286ac6a1e58c1490b0007963dd1438c9832a1a00b1ee8a1e44c1950d00f7450f2c602a868ba2879630514357430f2c60a485800b1eea61c84c1950d00f7530e4c602a868ba9872630514357530e2c60a485801eea61d88c0550d17530ec460a286aea61d84c1490b05d4c3b29810a1aba98765301242c5d4c3b29810a16ba98765432100c000061861d90c3d49a3281a000c30ecaa1c64d1940d001876550f2268ca06803b2a8796341503459543cb1a2881ab1a8796345202c00061877450e3268ca06800c3ba28791346503401dd143cb1a0a81a2e8a1e58d1440d5d0c3cb1a29016000c3ba98721346503401dd4c3931a0a81a2ea61c98d1440d5d4c38b1a29016003ba9876234150345d4c3b11a2881aba98761345202c17530eca684206aea61d94d0480b17530eca684205aea61d950c8403000269a61530ecb684264804d30a98756b42132409854c3a95a309922d4a1ea41184c9590c3d4823298e004d30a58796b42132409852c3c95a309922d6a1ca41184c9595438c823298e0130a58729b4613245ad43c90230992b2a8791046531c16b50f2c084264acaa1e581054c716550f2c08a263ac6a1e581148c50009a60b50f2d68426481305a8792b4613245d2c3948230992ba28719046531c0260b50e5368c2648ba5879204613257450f2208ca6382e961e581084c95d143cb020a98e2e8a1e581144c75d0c3cb022918a004c14a1ea6d184c917530ea408c264aea61c841194c705d4c3ab0210992ba98726041531c5d4c393022898eba98716045231405d4c3b28210992ba98762041531c5d4c3b1022898eba98761045231417530eca084263aea61d941048c517530eca084262aea61d950c84030000061861d90c3d4a1b281a000c30ecaa1c650d940d001876550f2286ca06803b2a8796431503459543cb21a881ab1a8796435202c00061877450e3286ca06800c3ba28791436503401dd143cb218a81a2e8a1e590d440d5d0c3cb21a9016000c3ba98721436503401dd4c393218a81a2ea61c990d440d5d4c38b21a9016003ba9876243150345d4c3b121a881aba98761435202c17530eca864206aea61d950c480b17530eca864205aea61d950c84030001e79e1530eca964264803cf0a987564b2132407854c3a925b09922d4a1ea50184c9590c3d4a03298e003cf0a587964b2132407852c3c925b09922d6a1ca50184c9595438ca03298e00f0a587294b613245ad43c92030992b2a8791406531c16b50f2c804264acaa1e590054c716550f2c80a263ac6a1e590148c500079e0b50f2c96426480f05a87924b613245d2c394a030992ba28719406531c01e0b50e5296c2648ba5879240613257450f2280ca6382e961e590084c95d143cb200a98e2e8a1e590144c75d0c3cb202918a003c14a1ea52d84c917530ea480c264aea61c850194c705d4c3ab2010992ba98726401531c5d4c393202898eba98716405231405d4c3b2a010992ba98762401531c5d4c3b1202898eba98761405231417530eca804263aea61d950048c517530eca804262aea61d950c840300001861854c3b2a190d920030c2a61d590c86c90061530ea486c3648b5287a943610256430f5286ca0380030c2961e590c86c900614b0f2486c3648b5a872943610256550e3286ca03800c2961ca50d86c916b50f2486c204acaa1e450d940705ad43cb2190812b2a8796431501c59543cb21a880eb1a879643520140006182d43cb2190d9200c16a1e490d86c9174b0e5286c204ae8a1c650d940700182d4394a1b0d922e961e490d84095d143c8a1b280e0ba5879643210257450f2c862a038ba28796435101d7430f2c86a402800305287a94361b245d4c3a921b0812ba98721436501c17530eac864204aea61c990c540717530e4c86a203aea61c590d4805017530eca864204aea61d890c540717530ec486a203aea61d850d480505d4c3b2a19080eba9876543120145d4c3b2a19080aba98765432100c0017530eca864200800]
def c11_0 : Holds (lvl 8 11 5 GE L12 L11_0 B11_0 = true) := ⟨by decide +kernel⟩
theorem g11_0 : AllGood 8 70781333153792 15 11 L11_0 :=
  lvl_sound (by decide) geq g12 L11_0 B11_0 c11_0.out
noncomputable def B11_1 : List Nat := [0xd75d75cf3cf744872d0ea20a80009e7aebaebba2489637510540013d75d75dd1244b39a882a002bacaeb238ee90a4e195c0550477485306cae02a8ba429876530155744712ce8a2098000279ebaebaee8a1258dd44150004f5d75d7745092ce6a20a800aeb2bac7dfba4923865701540fdd24941b2b80aa2e924a1d94c0555d141cb3a2882600027aebaebba2879643510540057595d6269dd24b1c12b80aa04ee925a0c95c05517492d0e4a602aae8a1e58d1441300057595d61e7dd24b1c29380aa03ee925a0d49c05517492d0ea4602aae8a1e590d44130015d75d77472d0ea48028802b2b8a974653011c55c4b3a291808a000ac38df4cf2b8a974653011c0011be99f5d75800575d758758015d75dd414a1b2b80aa02baeea2490d95c0550577512c864ae02a8ba89643527015457152e8ca602380008df4cfaebac002baebac3ac00aebaeea0a51d94c055015d7751248eca602a82bba8964725301545d44b23a9180aa2b8a974653011c0015d75d75d75712ce8a460228002baebaebba8963752401440036ddd4a19343a882a06eea52098dd44151752904ce6a20aaea4e099d1441300ddd4c2131ba882a2ea61099cd44155d4c1933a288260ba9872643510557530e4c68a2098ba98726435104c57152e8ca60238000237d33ebaeb000aebaeb0eb002baebba8297465301540575dd4493a32980aa0aeea259d094c05517512ce8a4602a8ae2a5d194c047000575d75d75d5c4b3a291808a000aebaebaeea259cd490051000baf75286c50ea20a817ba9486237510545d4a43139a882aba93862745104c02f75308c46ea20a8ba98462735105575306c4e8a20982ea61d890d44155d4c3b11a288262ea61d890d441315c54ba329808e0002baebaebaeae259d148c045000575d75d77512ce8a460288002cbba94365872105405dd4a4329b9082a2ea52195cc84155d49c32ba1082600bba9846537210545d4c232b99082aba98365742104c17530eca86420aaea61d94d0841317530eca8642098ae2a5d194c047000575d75d77530eca864200800aebaeea4e195d08411015d775306cae8420882bba9876534210445d4c3b2a190822ba98765432103c0055cc3b2a1908022ba8796435101c55cc3b2a19080a000]
def c11_1 : Holds (lvl 8 11 5 GE L12 L11_1 B11_1 = true) := ⟨by decide +kernel⟩
theorem g11_1 : AllGood 8 70781333153792 15 11 L11_1 :=
  lvl_sound (by decide) geq g12 L11_1 B11_1 c11_1.out
noncomputable def B11_2 : List Nat := [0xcd40ba9333502ec4acd40bb29238e18f744e92d06a20e809e79ee89d25a0d441d00004f38f35028a4ccd40a312b35028ca4dd13c4b21a883a0009ebaebaebba24896705136c0015d75d75dd1244b39a883600078e38e8841258e16dd500471dd2a414b9b083e08ee952249cd841f174a912ce6420faac42259d148d500004f38f34e28a4ccd38a312b34e28ca4dd143cb21a883a0009ebaebaebba28496705136c0015d75d75dd1424b39a883600077df7e8850258e16dd5003efdd2c214b9b083e07ee961249cd841f174b092ce6420faac60259d148d500013d75d75d77450f2c80a26d8002baebaebba28796435106c000e9a69d10a1cb042dbaa004d3ba58729436107c09dd2c3c921b083e2e961e590c841f558c3cb02291aa000aebaebba2879643510640079e7d77450f2c86a209800f3caa259d16cc05501e5512c8eb6602a82a896435b701555672d0ea2804b8000c30ebab18796435204c001865512ce8a2616a8032a896475130b541544b21a8b85aaba28796435105c017530eca86420096e2a5d188c04915712ce8a46023800237d33c31d6e2a5d188c04915712ce8a460238002b8df4ebaeae259d148c047000309d0492ac507522ab139d48aac487522a9e5492d0eb6602a8006280a915589c2a4556240a915432a496875130b5400d502f24ab540a492b75290a4e6c20f81a9c52495ba98452736107c5d4c3a921b083e5b8a9746230124000571be9d75d5c4b3a291808e000613a09525960ea4496573a9125950ea4493ca925a0d6dc055000cb015224b2b854892ca815224865492d06a2e16a801aa05e5496a8149526ea52159cc841f03538a4a9375308ace6420f8ba98756432107cb7152e8c46024800071c7aebba987654321004000e3d75d14820b1c2dbaa001ebae8a50058e16dd5015d7452862c10b6ea82bab89637514025c5d4c39321a882eab89674523011c0015d75d77530e4c86a209802baebab98716435204c00f752e84d06a20e8ba978264351075572102ce8a46a82ea61c990d441d55cc00b3a291aa2ae61c581148d52dc54ba3118092001b6dbba974268351074036ddd4bc1321a883a06eea52099c144db1752904ce6a20daae42059d148d50036ddd4c39321a883a06eea61099c144db1753084ce6a20daae60059d148d500ddd4c39320289b62ea61c990d441b55cc38b02291aa0ba9872643510655712c6ea2804b8ba98726435105d5712ce8a4602380000ae37d3aebab89674523011c000a27412c4ab41d4892ace75224ab21d489279524b1c2db80aa0015a02a4495670a91255902a4490ca9258e145c2d5002d40bcb12b50292c4dd4a432b99083e05a7149626ea61195cc841f17530eca86420f96e2a5d188c0490000e38f5d77530eca8642008001c7aeba290461385b754003d75d14a0309c2dbaa02bae8a50d84216dd50575712ce6a2804b8ba98762435105d5712ce8a460238002baebaeea61d890d441300575d75730ec286a409801eea5d18a0d441d1752f0c486a20eaae42185d148d505d4c3b121a883aab98061745235455cc3b082291aa5b8a9746230124002ebaf752e8c506a20e805d7ba9786243510740bdd4a43138289b62ea52189cd441b55c8430ba291aa005d7ba9876243510740bdd4c23138289b62ea61189cd441b55cc030ba291aa017ba98762405136c5d4c3b121a8836ab98761045235417530ec486a20caae259cd45009717530ec486a20baae259d148c04700000e38f5d77530eca8642008001c7aeba290465381b754003d75d14a0329c0dbaa02bae8a50d94206dd50575712ce8a2604b8ba98765432105d5712ce8a460238002baebaeea61d950c841300575d75730eca862409801eea5d1960c841d1752f0ca86420eaae42195d048d505d4c3b2a19083aab98065741235455cc3b282091aa5b8a97462301240016597752e8cb06420e802cbba97865432107405dd4a432b8109b62ea52195cc841b55c8432ba091aa002cbba98765432107405dd4c232b8109b62ea61195cc841b55cc032ba091aa00bba98765402136c5d4c3b2a190836ab98765041235417530eca86420caae259d144c09717530eca86420baae259d148c047000038e38f654112ce8a26380071c7b2a8096745131c00e3d9543cb022898e0aebba987654321004000e4350f2c08b663821a8096745b31c435072c0eb686808682259d16cc710d1c4b03ada1a0868c25a1d6d0d5d4c3b2a19082200acaea1e590d440705750f2c80a2638aea1e590d440d055cc3b2a190816000]
def c11_2 : Holds (lvl 8 11 5 GE L12 L11_2 B11_2 = true) := ⟨by decide +kernel⟩
theorem g11_2 : AllGood 8 70781333153792 15 11 L11_2 :=
  lvl_sound (by decide) geq g12 L11_2 B11_2 c11_2.out
noncomputable def B11_3 : List Nat := [0xaeda679638774ce8b306421180005d33cb1c3ba67495832108c00058e395849b28a04e58f395849b28a0002699638e56126ca280099e58e1dd3b4a429180c6000f2c70ee9da61148c06300163ce56126ca28001e19676304e808119e1c676304e80801e1c676304e8080387748b30ec20650803ba45987613028414859b28a11dd22cc3b1018c2381b274042e91661d88c0611c158ba0215849b28a00009a658e395849b28a002679638774f2c90a460318003cb1c3ba79684523018c0058f395849b28a00078659d8b9420203e786f9d8b9420200786f9d8b9420200e1dd24ac3b08194200ee92561d84c0a1052166ca283f7492b0ec406308dc6ca1010ba4958762301846e563080856126ca2800078659d8a1438202678699d8a143820078699d8a1438200e1dd2c3cb20091c200ee961e590084e1052166ca282774b0f2c8624108dc4ae1010ba5879643210846e437080856126ca28000679e79e52166ca280018618652760ca2805676502e80876304e80801864312c60b6e94c80f1b896705a432540dc4b03ad2192a2a896745b301740063712ce0a4874a81b896075243a545512ce8a2616e82ae259d148c04d0002e99e18676304e8080099e186762e5080801e186762850e08078619d940ba021d8c13a0200099e58e1dd4ba32c190846000f2c70eea5e1950c8423001e1c676304e808007963877530eca864211800f0df3b172840400f0d33b142870400c6c25a1d690c9503612d0ea4874aaae259d148c04d0005659659e19d940ba0200038e39e19d8c13a020013059ca8a560c72a280d963b6560c72a280163b6560c72a280387750b28ec20650803ba85947613028413059ca8a11dd42ca3b1018c2381b274042ea1651d88c0611c158ba0215831ca8a00163b6560c72a2803877512a8ec20650803ba89547613028413059ca8a0fdd44aa3b1018c2371b284042ea2551d88c0611b958c20215831ca8a003877530eac802470803ba98756402138413059ca8a09dd4c3ab21890423712b84042ea61d590c84211b90dc20215831ca8a0109cb402dba5322a796845b30174153cb4228985baab8967452301340005659659e19d940ba0200038e39e19d8c13a020012859cb0a560a72c280b963ae560a72c280163ae560a72c280387750b2e8c20650803ba85974613028412859cb0a11dd42cba31018c2381b274042ea165d188c0611c158ba0215829cb0a00163ae560a72c2803877512ae8c20650803ba89574613028412859cb0a0fdd44aba31018c2371b284042ea255d188c0611b958c20215829cb0a003877530eca802470803ba98765402138412859cb0a09dd4c3b2a1890423712b84042ea61d950c84211b90dc20215829cb0a0109cb042dba5322a796485b30174153cb2428985baab89674523013400038e3d75dd4c3b2a190802000b2cb2ce06c9d01002cb2cdc6ca10100b2cdc4ae1010aeea61d950c841315730eca8624098eca05d010001c71c7382b174040071c7372b1840401c73721b84042bba98765431204c55cc3b2a1908263b182740400ab98765432100456720ca2856126ca28038e43306ca0f748c807219386507ba46410c9832c3dd232ba9876543210640163730eca09446a81b9806574a23545530eca87620e806e42195d288d5154bc32a1d883a0aa5d1960ec41d5d4c3b2a190832001c6e61d9410a8d5037300cae8546a8aa61d950c6c1d00dc8432ba151aa2a97865431b074154ba32c18d83aba987654321064055cc3b2a19081a000]
def c11_3 : Holds (lvl 8 11 5 GE L12 L11_3 B11_3 = true) := ⟨by decide +kernel⟩
theorem g11_3 : AllGood 8 70781333153792 15 11 L11_3 :=
  lvl_sound (by decide) geq g12 L11_3 B11_3 c11_3.out
noncomputable def B11_4 : List Nat := [0xd73c7276f4810815cf1c9dbd2042015cf1c9dbd204204f1bf0775280e811bf0773480e83f2771480e9276f48108015cf1c9dbd204204f1bf0775280e811bf0773480e83f2771480e9276f4810804f1bf0775280e811bf0773480e83f2771480e9276f48108126cf4810c9b45203b26d14e08b9dd44822041b4d203b06d34e08b9dd4c0220e6d35008c1dd4b82241dd4a03a041b54a03b06d52e08b9dcd40220e6d53008c1dcd382241dcd203a0e6d51208c9dc5382249dc5203a49dbd20420015cf1c9dbd204204f1bf0775280e811bf0773480e83f2771480e9276f4810804f1bf0775280e811bf0773480e83f2771480e9276f48108126af4810c9ac5203b26b14e08b9dd44822041acd203b06b34e08b9dd4c0220e6b35008c1dd4b82241dd4a03a041ad4a03b06b52e08b9dcd40220e6b53008c1dcd382241dcd203a0e6b51208c9dc5382249dc5203a49dbd2042004f1bf0775280e811bf0773480e83f2771480e9276f481081264f4810c9945203b26514e08b9dd4482204194d203b06534e08b9dd4c0220e6535008c1dd4b82241dd4a03a041954a03b06552e08b9dcd40220e6553008c1dcd382241dcd203a0e6551208c9dc5382249dc5203a49dbd204201262f4810c98c5203b26314e08b9dd448220418cd203b06334e08b9dd4c0220e6335008c1dd4b82241dd4a03a0418d4a03b06352e08b9dcd40220e6353008c1dcd382241dcd203a0e6351208c9dc5382249dc5203a49dbd2042045d4b3a291808600,0x35873c727568e10804f1bf0175286e801861c05d4a1ba046fc1d5a483a0fc9d5a403a49d5a3842004f1bf0175286e801861c05d4a1ba046fc1d5a483a0fc9d5a403a49d5a3842015d75c9dbd20420575d7276f48108126cf4810c9b45203b0756920e841b4d203b2756900e927568e108004f1bf0175286e801861c05d4a1ba046fc1d5a483a0fc9d5a403a49d5a3842015d75c9dbd20420575d7276f48108126af4810c9ac5203b0756920e841acd203b2756900e927568e108015d75c9dbd20420575d7276f481081264f4810c9945203b0756920e84194d203b2756900e927568e1080575d70175286e815d70773480e8572771480e9276f4810811752ce8a460218eea5a1d49004b11752ce8a46022800,0x678df80ba9347403c39ce462dd0100ae78e52de8c210033cf93ab4708400c390ab47384233819b74043918b740400ae78e52de8c210033cf93ab4708400c390ab47384233819b74043918b74040278df80ba9347408df84b9a30741f94b8a307494b7a308400cf3e4ead1c210030e52e8dc2109467a3084e066dd010e462dd0102519e8c219468a307612e68c1d08469a307652e28c1d252de8c21000ae78e52de8c210033cf93ab4708400c390ab47384233819b74043918b74040278df80ba9347408df84b9a30741f94b8a307494b7a308400cf3e4ead1c210030e52e8dc2109457a3084e066dd010e462dd0102515e8c219458a307612e68c1d08459a307652e28c1d252de8c2100278df80ba9347408df84b9a30741f94b8a307494b7a308400cf3e4ead1c210030e52e8dc2109427a3084e066dd010e462dd0102509e8c219428a307612e68c1d08429a307652e28c1d252de8c21001c71dc2ae4e110071dc2ea4e1101e02ea4dd1202ea4d1d024e9d042193a84107612e68c1d083a94107652e28c1d252de8c2102b3ba9687524012c1dd4b43a8a01163ba9687524013411752ce8a46023800,0xcf1be9c055c9a3a013c72f6946108038e38f0157268e80267a05c8c39a046fc4da5183a0fcc5a5183a4bda518420038e38f0157268e80267a05c8c39a046fc4da5183a0fcc5a5183a4bda5184200e38e9c055c9a3a00786697230e0806877230e08817230e68038f1369460e80f3169460e92f69461084bb25184330c9460ec4da5183a112c9460ecc5a5183a4bda5184200038e38f0157268e80267a05c8c39a046fc4da5183a0fcc5a5183a4bda5184200e38e9c055c9a3a00786697230e0806877230e08817230e68038f1369460e80f3169460e92f69461084baa5184330a9460ec4da5183a112a9460ecc5a5183a4bda51842000e38e9c055c9a3a00786697230e0806877230e08817230e68038f1369460e80f3169460e92f69461084b92518433049460ec4da5183a11249460ecc5a5183a4bda518420038e3c055c9a3a00e3c855c1a3a03c855b9a42405d49a3b0157268e8023d0c481a8f4312609a5c8c38206f431280a1dc8c382205c8c39a049d2388432749020ec4da5183a10749220ecc5a5183a4bda5184211752ce8a46024800]
def c11_4 : Holds (lvl 8 11 5 GE L12 L11_4 B11_4 = true) := ⟨by decide +kernel⟩
theorem g11_4 : AllGood 8 70781333153792 15 11 L11_4 :=
  lvl_sound (by decide) geq g12 L11_4 B11_4 c11_4.out
noncomputable def B11_5 : List Nat := [0x21861c05d4a1ba04f1bf0175286e804f1bf0175286e801861c1d5a483a01c9d5a403a49d5a384200573c7276f4810813c6fc05d4a1ba046fc1dcd203a0fc9dc5203a49dbd2042013c6fc05d4a1ba046fc1dcd203a0fc9dc5203a49dbd20420061870773480e8072771480e9276f48108126cf4810c9b45203b0756920e841b4d203b2756900e927568e10800573c7276f4810813c6fc05d4a1ba046fc1dcd203a0fc9dc5203a49dbd2042013c6fc05d4a1ba046fc1dcd203a0fc9dc5203a49dbd20420061870773480e8072771480e9276f48108126af4810c9ac5203b0756920e841acd203b2756900e927568e108015c6fc1dcd203a0fc9dc5203a49dbd20420575d6e1751268815d6e175306885701752e6890175286e8127448e10c9d12403b0773480e841d12483b2771480e9276f481080575d6e1751268815d6e175306885701752e6890175286e8127428e10c9d0a403b0773480e841d0a483b2771480e9276f4810811752ce8a46021a06a58c149d2cb11752ce8a46025800,0x679e37e0eae501d009e37e0eae501d027aca827643969ca190e583ab94074009e37e0eae501d027aca827543969ca150e583ab94074027aca857243969d6090e583ab9407409e79e12ea40dd0279e12e680dd09eacd9d4a52acda14a50000e37e0eae501d0237d379b08a34409a675438669a150dd83ab940740237d379b08a34409a672438669a090dd83ab940740ae79eacda14a502a09d90e5a728643960eae501d00237d379b08a34409a5724386696090dd83ab940740ae79eacd618a502a09d50e5a728543960eae501d00ae79ea15ed0e502a15c90e5a758243960eae501d0278ab9674523011445d4b3a291808a9ba8765432103c07752d0ea48028800,0x13c33cf84ab9307400eb237e12ae4c1d00030e12ae40dd08df84ab9307400e37e12ae40dd02a1c91965a7824659612ae4c1d00032cb84ab9307400c384ab90374237e12ae4c1d000eb237e12ae4c1d0237e12ae40dd0a875462969e1518a584ab93074009e37e10ec2a5d0237e10ec269d0a64b85296ad1a14a502b9dbab468529403e79e0e6e901d0279e0eae501d0a64b85296ad1a14a5000e79e0e6ad01d0279e0ea6d01d0a64b85296ad1a14a50210d82a5d87360a945e2ae4c11078360a9461eae4c11212ae4c1d000032cb84ab9307400c384ab90374237e12ae4c1d000eb237e12ae4c1d0237e12ae40dd0a876452969e1914a584ab93074009e37e10ec2a5d0237e10ec269d0a54b86296ad1618a502b9d7ab458629403e79e0e6e901d0279e0eae501d0a54b86296ad1618a5000e79e0e6ad01d0279e0ea6d01d0a54b86296ad1618a50210d42a5d87350a945e2ae4c11078350a9461eae4c11212ae4c1d0009e37e10ec2a5d0237e10ec269d0a24b86596ad0a196502b9cbab428659403e79e0e6e901d0279e0eae501d0a24b86596ad0a1965000e79e0e6ad01d0279e0ea6d01d0a24b86596ad0a19650210c82a5d87320a945e2ae4c11078320a9461eae4c11212ae4c1d00279c71e12ae4c1d001c7783b0a94407873b0a944843b0a97401c7783b09a4407873b09a44843b09a74212864c1dab4675294ab468529409ceea5a1d49005107752d0ea280488aea1e590d44190565750f2c86a20b83ab9687514025c5750f2c86a20c809caae1e590d441707752d0ea2804b8aea1e590d441904dd43b2a190822000,0x18df4dc26cea11003ae37e126ce81d000f9e37e0eea501d000cf3cf849b3a0740030c383ba9407407d3739a8b04413839a7b044839a4b074002b8df80b9a437400e37e126ce81d0030e02e690dd07d3789b3a04413879b3a044849b3a074003e37e12ac24dd00f3e0eea501d07d373ba980441383ba9704483ba9407400f0e79e0e692c1d003cf83ba94074279dceea601109e0eea5c1120eea501d000c384b9a30741b6dceea601106e0eea5c1120eea501d020daa501d836a97045e26ce8110736a980461e6ce8112126ce81d0002b8df80b9a437400e37e126ce81d0030e02e690dd07d3789b3a04413879b3a044849b3a074003e37e12ac24dd00f3e0eea501d07d373ba980441383ba9704483ba9407400f0e79e0e692c1d003cf83ba94074279dceea601109e0eea5c1120eea501d000c384b9a3074175dceea601105e0eea5c1120eea501d020d6a501d835a97045e26ce8110735a980461e6ce8112126ce81d0009e37e0eea501d0237e02e690dd07d373ba980441383ba9704483ba9407402b2cb73ba980440b83ba9704483ba9407400c384b9a30740b2dceea601102e0eea5c1120eea501d020e68901d839a27045e26ce8110739a280461e6ce8112126ce81d00271c770b9a83440780b9a734480b9a437403cf83ba94074071dceea601101e0eea5c1120eea501d021244e81d87913a045ceea6011078913a0460eea5c1120eea501d00ae70ba9687524316c105752e8ca602392ea5a1d48c055045954ba3081a8e4ab968751032544dd43b2a190826000]
def c11_5 : Holds (lvl 8 11 5 GE L12 L11_5 B11_5 = true) := ⟨by decide +kernel⟩
theorem g11_5 : AllGood 8 70781333153792 15 11 L11_5 :=
  lvl_sound (by decide) geq g12 L11_5 B11_5 c11_5.out
noncomputable def B11_6 : List Nat := [0x31be9c1d584a3a046fc05cd21ba0061861c24d1d83a0099e936050e6801870173486e83e99e8e5730068099e8e5730068405cd21ba0017393a67a4d81439a00fc699e8e573006803e99e8e573006810173486e801965a70934760e80267a4d81439a07a69c1dd4a03a01e7c1dd4a03a0936050e680061c05cd21ba05c71a395cc01a03efa3cd9401a10173486e801870173486e836db6905720e680db6905360e6841dd4a03a041b54a03addd4bc2b1a1084a2ea5e1590c84252395cc01a0377530eac6842128ba9875643210948e5730068405cd21ba00017393a67a4d81439a00fc699e8e573006803e99e8e573006810173486e801965a70934760e80267a4d81439a07a69c1dd4a03a01e7c1dd4a03a0936050e680061c05cd21ba05c71a395cc01a03efa3cd9401a10173486e801870173486e82ebae905720e680bae905360e6841dd4a03a041ad4a03abdd4bc329a1084a2ea5e1950c84252395cc01a02f7530eca6842128ba9876543210948e5730068405cd21ba0013965c1dd4a03a04e7a69c1dd4a03a01e7c1dd4a03a0936050e68046fc05cd21ba05c71a44d9039a03efa4594839a10775280e8038e3a415c839a00e3a414d839a10173486e840548a1ba3a504ac3909db421282561c48eda12415c839a00e940b30e4276d084a05987123b684905360e6841dd4a03a00065970757280e805965a44d9039a0165a4594839a10775280e813ce1752d0ea4862d8270ba9687254316c24d81439a08e553006a5d4b43a9180aa12ea5a1c94c0555ca09b292001870173486e816815250ecb662d840a298765b316d0775280e810734480eba0c91832dc53a1d04a4c196e29d405cd21ba0405293a4b598923ba9687524017c4dd43b2a19082a000,0xc6fa6f3611468815cf1d42bda1ca015cf1d433da1ca0573bf4eb16872950af68728001c6fc1d5ca03a0061c750af68728150aec872d3ac321cb0757280e80061c750cf68728150cea872d3b42a1cb0757280e801cf3c1d5ca03a04f3bc5d481a213c3dd481a2425d481ba04f3bc5cd01a213c3dcd01a2425cd01ba10745280ed3ac5a1ca542bda1ca0001c6fc1d5ca03a0061c750af68728150aec872d3ac321cb0757280e80061c750cf68728150cea872d3b42a1cb0757280e801cf3c1d5ca03a04f3bc5d481a213c3dd481a2425d481ba04f3bc5cd01a213c3dcd01a2425cd01ba10743280ed3ac5a1ca542bda1ca0006186f36114688134cea870cd342a1bb0757280e801861c1dd4a03a0061c1dcd203a150aec872d42bda1ca0542bb21cb4eb0c872c1d5ca03a001861c1dd4a03a0061c1dcd203a150cea872d433da1ca05433aa1cb4ed0a872c1d5ca03a045d4b3a29180868ab9674523012c45d4b3a29180968ba9674523014410435260cae966800,0x279e7c05cd21ba0561c6fc24d9d03a001f391bf0173486e801c6fc24d9d03a0061c05cd21ba0fa6f13674088270f36740890936740e8001f391bf0173486e801c6fc24d9d03a0061c05cd21ba0fa6f13674088270f36740890936740e80079e7c255849ba01e79f36b04e8681f36ae5086936a850e6801e19e7c1cd2583a0079e7cdac13a1a07cdab9421a4daa1439a001870973460e836db9dd4c0220dc1dd4b82241dd4a03a041b54a03b06d52e08bc4d9d0220e6d53008c3cd9d022424d9d03a000571bf0173486e801c6fc24d9d03a0061c05cd21ba112a04e86bca81421b0936740e8013c6fc1dd4a03a046fc05cd21ba0fa6e775300882707752e0890775280e80073cf0757280e80baee775300882f07752e0890775280e812050ae86aebb9dd4c0220bc1dd4b82241dd4a03a041cd2a03b0734ae08bc4d9d0220e734b008c3cd9d022424d9d03a0013c6fc1dd4a03a046fc05cd21ba0fa6e775300882707752e0890775280e80073cf0757280e80596e775300881707752e0890775280e8120b04e86965b9dd4c02205c1dd4b82241dd4a03a041cd1203b07344e08bc4d9d0220e7345008c3cd9d022424d9d03a004e38ee173506880f01734e6890173486e8078e3b9dd4c02203c1dd4b82241dd4a03a042489d03b0f227408cdac13a1a0f1227408cdab9421a4daa1439a0079d5cb43a9200962741b96385a7026c105752e8ca6023a06e58dd690097045954b9b08229a3ba9687524017445d4b3a29180aa000]
def c11_6 : Holds (lvl 8 11 5 GE L12 L11_6 B11_6 = true) := ⟨by decide +kernel⟩
theorem g11_6 : AllGood 8 70781333153792 15 11 L11_6 :=
  lvl_sound (by decide) geq g12 L11_6 B11_6 c11_6.out
noncomputable def B11_7 : List Nat := [0x6b9e37e10ec2a5d003c38df3b2418704003c38df3b14287040033cf84ab9307400c384ab903741f4ceca05d0104cec9c61010ec9061c1000ae78df843b0a97400b0c30cec9061c1008df843b0a97408df843b09a741fa85b64794a856b479610ec2a5d00070c30cec50a1c1008df843b0a97408df843b09a741fa85b64794a856b479610ec2a5d000c36db843b0a97400f3cf839ba407403cf83ab940741ba85b64794a856b479612ae4c1d00030c3839ab407400c383a9b40741ba85b64794a856b479612ae40dd0084360a9761cd82a513b28174041e0d82a513b27184043b2418704000ae78df843b0a97400b0c30cec9061c1008df843b0a97408df843b09a741fa86b54794a865b479610ec2a5d00070c30cec50a1c1008df843b0a97408df843b09a741fa86b54794a865b479610ec2a5d000c35d7843b0a97400f3cf839ba407403cf83ab9407417a86b54794a865b479612ae4c1d00030c3839ab407400c383a9b407417a86b54794a865b479612ae40dd0084350a9761cd42a513b28174041e0d42a513b27184043b241870400278df843b0a97408df843b09a741f4de0ec2a5104e1cec2a51210ec2a5d003c32cb3b241870400b2de0ec2a5102e1cec2a51210ec2a5d00b2de0ec269102e1cec2691210ec269d084a2930761e8a4c11783b0a9441e28a4c11873b0a944843b0a974003c31c73b14287040071de0ec2a5101e1cec2a51210ec2a5d0071de0ec269101e1cec2691210ec269d084a1930761e864c11783b0a9441e2864c11873b0a944843b0a974003821a9306574b34410d49835ba29a82196305b74a6411572ce8a46026a0aa59d144c2dd10552ce8b6602ea08658c16dd299011752ce8a46026a28a59d144c2dd11452ce8b6602ea08658c16dd29904dd43b2a190832000,0xbe99e1c71c9a00c3a955b420004cf0df7e4d0421d4aada10007c255c81ba41cdd023a0573c6fc25d481ba005865970737480e801e5970975206e805c71852cbb09c15a4a01f7c295e584e0ad2504255c81ba000e18e3c1cdd203a0098e3c25d481ba00f1c60b52ec3076492807df05a796183b249410975206e80061861c25d4983a001861c1dcd203a036db7752f0ac864214806dbba9875643210a410975206e80267b6dc1cdd203a009a70737480e837734f0ac6824138b9a8756341209d0737480e801e7c1d5ca03a0ddd4bc2b219084e2ea61d590c842741cdd203a04235481ba04b26c2e957128025396174ab89568304e608000573c6fc25d481ba005865970737480e801e5970975206e805c71cad03b0c1d924a01f7e569c1860ec92504255c81ba000e18e3c1cdd203a0098e3c25d481ba00f1c734a0ec2705692807df9a57061382b49410975206e80061861c25d4983a001861c1dcd203a02ebaf752f0ca864214805d7ba9876543210a410975206e80267aebc1cdd203a009a70737480e82f734f0ca6824138b9a8765341209d0737480e801e7c1d5ca03a0bdd4bc32a19084e2ea61d950c842741cdd203a0422d481bb37410c2e8a47289ba8061745239568304e6080013965c25d481ba00e3c1dcd023a038e581a48c3a955b420072c0d0661d4aada10425d481ba005865970737480e80165965dad244b399083e002cb2ed6a1259cc841f010975206e805971361486e81738254ac3b0d994209c129661d86cca110957206e810547280ea95424b39d883eb573961a414a92259cec41f5ac1cb0d2425d481ba000e18e3c1cdd203a0038e38f74a912c6e240f80071c7ba58496371207c041dcd023a00e3c25d481ba03ce1492b0e2c76508270a45987163b284425d481ba040ca5183ab45092c6e360fad5d298a505a24896371b07d6b094c5290975206e8006185d4b4390a1ab609ccaa59d14602dd07452ce82a116e86ea1e590d4821015c154b21a8b85aa16ea1e590c841f5aa04b09204f1452c862a0f6a85ab8796341207d6a614c4284dd43b2a190836000]
def c11_7 : Holds (lvl 8 11 5 GE L12 L11_7 B11_7 = true) := ⟨by decide +kernel⟩
theorem g11_7 : AllGood 8 70781333153792 15 11 L11_7 :=
  lvl_sound (by decide) geq g12 L11_7 B11_7 c11_7.out
noncomputable def B11_8 : List Nat := [0xc6fa67bc15c81a2011be9bc1905ca2007c61be703748e0800679ef057260880186f057206881c38a5d02015cefa67bc15c81a20016fa6f0641728809befbef9b8dd420200269a699b8d5c20200386f057260883c15c81a23c1905ca2000e78670e297408118e3c6f0572068800efbe6f563080809a66f43708083c1905ca20019679e7b9cd94022000679e7b995cc02200db6dbc15c9822036dcdd418b382924e06e6ea1c58c149270f0641728800186db6f057206880061b815cc1a20d87375062ce8a4138039ba8716345209c3c15c81a200d9c0dd3a021c0dd23821c38a5d020015cefa67bc15c81a20016fa6f0641728809befbef9b8dd420200269a699b8d5c20200386f057260883c15c81a23c1905ca2000e78670e297408118e3c6f0572068800efbe6f563080809a66f43708083c1905ca20019679e7b9cd94022000679e7b995cc02200baebbc15c982202ebcdd41b0b82924e05e6ea1d84c149270f0641728800186baef057206880061b815cc1a20b8737506c2e8a4138039ba8761345209c3c15c81a200b9c0dd3a021c0dd23821c38a5d02004e5865d6703748e080038e3cef057206880573ce6e375080813ce6e35708083cd8141a2f05720688005be9bc1905ca20165bc1d814a2159659b8dd420201659b8d5c2020f0641728800e3b8a14985345aba01dc50a8c25a2d5d126d16434ea08c9e0c82e5101e0aa4c115ba8796432107c2dd424b399083eb97146524001cf0ce1c52e810071c7782b9034401c71cdeac61010071cde86e10107829b0345e0ae40d100071de0ec0a5101c3219486573ba0ac5d4c232b99085637ab1840400c8651d960ee82b17530eca8642158de86e101078320b94401e28e45d2d8095d114736e82c04aea4da2c869d4119038cc11822940a50e3276d084a05187293b684f0641728800196e825260cb714e80374129306ab85744394b182d8a53238714ba0402e0ea59d14482dd10752ce8b6402ea1ca58c16c529901a50c3902814b30ec56630840a598761b328470e29740801c0cd3a027752b0e4c802f891438527ba607d74640ca284dd43b2a19083a000,0x430c3709b3a84408df4dc26cea1100ae37e02e690dd0030c383ab94074251969ce19465a83760eae501d0009e37e0eea501d00f3cf809ba43742918a5c21a462980760eea501d00278df83ba9407408df80b9a43741f4dceea601104e0eea5c1120eea501d000c30c383ba9407400f0c373ab980440383ab9704483ab940740030c373ba980440383ba9704483ba940740836a940760daa5c11739a8b0441cdaa6011839a7b044839a4b074000ae78df83ba940740278df83ba9407408df80b9a43741f4dceea601104e0eea5c1120eea501d002b8df80b9a4374211465c0d7451980360eea501d000c30e0eea501d0030dceae601100e0eae5c1120eae501d0030c373ba980440383ba9704483ba940740839a540760e695c1173ab980441ce69601183ab9704483ab9407400278df83ba94074210869cc17421a83060eea501d003cb2e02e690dd00b2dc26ea0d102e026e9cd12026e90dd00f2cb73ba980440b83ba9704483ba94074083a2940760e8a5c1173ba980441ce8a601183ba9704483ba94074001c71dc26cea110071dceea601101e0eea5c1120eea501d0071dc2e6a0d101e02e69cd1202e690dd0839a410760e69c41173ba980441ce6a041183ba9704483ba940740038a196305274b2c40d4b1bad8211681296045a37b6c11572ce8a46025a0aa591d6c0c5b045d4b39a8a01168a296405173b6c45d4b3a29180b6000,0xb6b963ce0038f381f3b9d5844a200dae5ced343704a80269ced343704a813bcd05c1a24ef341706880038e3ce01f3c726b64e90801f3c726b648f080e7371408b9cd458220269963b4d0dc12a0079e3b4d0dc12a00efbec575122a80fbec575302a849ad93a420079e3b4d0dc12a00e9a6c575122a809a6c575302a849ad923c200ef72714088f70734088e73516088001861ce0173c724966cb080173c724966ad080c537142ab14d458aa02e99e1bcd05c1a2005961bcd05c1a2006db6e775120880db6e7753008849259b2c2005961bcd05c1a2006baee775120880baee7753008849259ab42006d725142a8d705342a8c535162a804b21ba9432a86ec50b14dc50aac535162a8079e5b14d458aa04933aa1c31c71b14d458aa0471b14d458aa126ea96508039cdc5022e7351608812c86ea50caa1bb14324c8ae70b14d458aa04b39a29432ae68c50c933aa1c2c535162a8126ea8c50c9bb22942e8426ca17351181ce6a2c11000]
def c11_8 : Holds (lvl 8 11 5 GE L12 L11_8 B11_8 = true) := ⟨by decide +kernel⟩
theorem g11_8 : AllGood 8 70781333153792 15 11 L11_8 :=
  lvl_sound (by decide) geq g12 L11_8 B11_8 c11_8.out
noncomputable def B11_9 : List Nat := [0x5f7df3df975b64384007df3df976b543840071da860ae550629ba8155a28a6c55002eb0f2cf3da860ae5500278d39b546738401c74d39b54673840232d34d8a6ea055004d368a29b1542516d9ce19b5467384000f79b0a834473ba08944790ba834400eb7d37a839b04401866a0815897146535a0a865d5987a36545ce6a2c11002b1c773ba0894400db4de6c2a0d10071db56837b19420ab400e9ab41cd8ba1055a07a839b0440033c36e6d915ce1000c30dceea24110030dceea601106e5d6d8d2125d5acd2178a0b9344003cf3dce6e281102698d5d216eea61159cc842d17530eac8642169ce6a2c110078a06934595e0c2a506ca514b9c52a030dce0657890a341b29452e694b00c37387a839b044002b1c773ba0894400d74de6c2a0d10071d7568371b9420ab400e9ab41c8dba1055a07a839b0440033c35e6d519ce1000c30dceea24110030dceea601105e5dad4d2125d96cd2178a0b9344003cf3dce6e281102698d5d215eea61195cc842d17530eca8642169ce6a2c110078a05934595e0e82506ca514b9c2d2030dce065789a0341b29452e68b500c37387a839b04400619b8a255aa066c9518a62ac5500,0x2bb6f8e1cedbb410aa58549da000171d75d75cde69a2d4410a50000e5873976348ca1280038e38e4f27496a210d380270e7b1632905409e381259076a43b84135690c2e04a6dad668188500003ac9d71db9ec69d94250005c30c70e39ab4861702536c000b8eba699bcd2c5b08214a000b1e781259076a43b8400e393c9aa5d08434e04dda0ad5042a4ed10aed528364612ac58ca4150000378b9a30449de60eac11070ab98345cea62c110078093a644f6c73db6e251894ec69c2700006f96fca2c3815598b42005c37eea61195cc842f00fb775308cae6421881b684b73195a02ac2ca35c190d384eba9846573210bc0002f596196fc2bb0ca559184a000739a08244b2cb2ee5c950184e2a5003e39695316cae64218802de12d8c65680ab072e4c80a37152ac69194250005d75d7b79a58361042940039f3cb8a1930452dba007ac61c8ea6d5902f04a054293db09c282196435b70aac0038f08af2055662d08071e1e4d52e8409a704a32d380af0c6335608a56805e737a968b52401940e7530a08d924c30d212474ed690a20ead628d8492caa614590003eb5c73e7971432608a5b7400098e7a6dc4a35a990d384e000b1d32ec69d9425001c78793a4b510269c13c91d3b5a42883a2c9e6186900030cb2cb397254061b8a9400265a69bc25c98b2d0156002cbb9726405138a9409ca2c5013d98b4212a61d96cc843142bb54a0d9184a00130d3ba9876543210bc026bdbcd341a88214a0ac61caea4d5902f128150a4f6c270a086590d6dc2ab00269dd4c3b2a19086204da12e4c5d680ab0b28c507634e13aea61d950c842f0108af4053662d08dea562d8900650f0c7734208a56ad628d849000739b0a845e80e6e111e242acd100]
def c11_9 : Holds (lvl 8 11 5 GE L12 L11_9 B11_9 = true) := ⟨by decide +kernel⟩
theorem g11_9 : AllGood 8 70781333153792 15 11 L11_9 :=
  lvl_sound (by decide) geq g12 L11_9 B11_9 c11_9.out
noncomputable def B11_10 : List Nat := [0x5f6e71c39db7eea61d950c843300003e3af386bd8b1948520003973865d8b22d04a000e38e38f374030ea486d48008e78cee69a1d4410a5013c67374d002ae852826e821890c55db5a854b10a00007595ce3b73d8b3ad04a00118618f1d93c9b0d2005658f3d9b09385200e3d9b49385209d89b948525bb0c985200118618f1dabd230ca004eb8f3da30ab84a00e3da352b84a07d8a3ad04a5bb0d204a00461861c728306ad6f440f8000c30e3914835a7b6207c001861cdd040aba131d20030ec9e4d86900ed5e9186526e82195d084e95abd230ca0011c7185d4c32ba109d202b814935a7b6207c77350cae02492809e1064d5ade881f1cdd43083a924a09ba0684213756d68352e608000d9ef86bbf6b308d4e642178000b6c74dbb598647a2301bc003639eddcac32195380de000cb7ce5c86a2d5902f00db238985295c4ca19d040cae966255acc23539908620002d70d72df8746192ba530940003ae7af2c2e648114b6e80175d7b39a587610429400eb8c213ad05b49da0920a8547b613850632c84b6e1558001cb2cb926371b8405a740059659042d1cb0ba5ca0072c5209d5ac2a4ed0409d4a3db281428139647b520aac0128d4ae02d1b49380b04af2095662d082b9ceea5a1d49006504a55c32b8091aab249861542692e1841d48d55a9d430925944ad0b20007a63a67b70e8d2364b40728000bac5c73d7b167290a4002c74cbb1675a0940071dea4161084eda904f29570cae0246a89a4b86107523556512b42c80016196196e10b472c249728002d34d3420a58796b31840059680550b36ec27081396231740b8a57439cd42b580924ab761930a4004d34ece6a159c04925015bc8a1183545aba53ba896742107c0069b4395a500ac9da0920a58746b318506328ca4f741582b98ba76204513b44c5d33812a18dab361270a41e48d5006a2da75a9d43092000786b867b9cd2c5b08214a000f3cf3d44e926e1d8821001e7a10542cbdb09c203e459c8e2902d5d0e10a74d243692add869025000f3cf20853a6971b49404ee3284714c16ae96cea2491d841f0019ecf0568a2152768204e926dd58821409ca35b92d05609e6e29d950084ed13714ce8a40636ad1855c2507293548a10b69d64930c2a8001861bd48429218b5d2003791432608a5b744abd23082f2468a2114d73800dc650caa0196dd144f26c20b949a2d400b5ce0825709a43b61856ae68c50813a9dd4c3b1200be16cea61099c05f1dd4c32ba1084a094ab687510325566b30e0884d25b400ab992ab42a87034b3894a074000]
def c11_10 : Holds (lvl 8 11 5 GE L12 L11_10 B11_10 = true) := ⟨by decide +kernel⟩
theorem g11_10 : AllGood 8 70781333153792 15 11 L11_10 :=
  lvl_sound (by decide) geq g12 L11_10 B11_10 c11_10.out
noncomputable def B11_11 : List Nat := [0x634e38cb8e33b2946578a109c0002e99658e1bb0a1581cc52ca0005cb4c79741326b05a8744c3b1d10daa03ab5631842400132d34d353ba896742107c001e59e7cba0993582d43a002cb5b3a984267017c0bcba091832dc53a24e1ade944901d59ba841225a3b1a9420002ef963861c9b95c50ab205e0136db76142b0398a5940002e5aebaeb943ad024b09dc20001cb1c798763a21b54074005965adc8410a39b54202b8dca6d922840d65049dd432ba1083ab2894615400030e30e35b1839247a607c00069b61c9c35bd289203a005d70e61daacd48411f005a727750cae8420e80b321705a8496b9c3b2c54985a10cab28946154b4763528400074d7aeb93ba8657421074000e9d759cdd343a9200be004d34e45508dc2e29a7015a726e4a802d7153813420a58796b318424d02c3909db4293ba8657421074000b8e1c931ac205bd0de2b729b648a103594007ae7c9b92a030dc54e0032963548b07a1bc1f04cf752608a36801a4d51eca286f454db3989022da1d962a4c2d08655944a30aa0057192052c3cb598c208c26ea184dd49270b747308240ed0a02e9c9a5144ed012774d0ea4802fa5d048c196e29d0f7530ca684212acdd4209100003db4c30c395b8237a6401bc016fbeec285607314b280001df2c71e61d8e886d501d00058e1864a0926f4d1637803c30524638a97b1bc2f0c4f5609262b68002cb2cb951432b8706a9c013cf1c58513a2b498da0277ab968425301944ba0993582d43ab563184240008cf3e72cf9741326b05a87400039f39f3cd9d432a39083e00073cf9c812a166dd84e1001e79e50ea15228d670803cf9732451b06a89c07cb9922b580d44e261dae944c901f4ba0993582d43a000230c30e33ba59841207684002658704a8c6134f63784deae5a1094c06500061a5484289b935c200e4e1ade944901d0ead1356860252ad1d8d4a100074e73792456b01a89c026994d02c3a09db4204d00aa166dd84e10617502d2ea493a26add880c552d004677350ca8e420f88b1539247a607cf2568c2114a72826ce9a1c95005d5a451381a000d8e38efbeb072f6254c08f800030c36db5389b7a612407c001edbe10ed34a562693806db2958a407b316840d9a435cd092b84e096612acc1d86143a10528db49da0005c71c77d1660aacc1d86100038e38f25662914ae0d380071cb98760a52b1349c00e8a3120774e4d0858493a21b6707d30ec74436a80e8000c35c0dc952586e2a700b9c3cd5b290823e21ce56c4a9811f3c235c90d2984a0038b3a974562017c4931b8dc202d3a26c5cd8922941d5b04d128a5ac5148b2001e186d8692b1440f662d08000c30c39b2341578a609c001869ca4359d092b84e0039b3518426a707c20ac04d39db1429386b7a5124074000638e1cd91a32bc5084e003c383ba72194650bc06ead1356860252801e1d08e996c642f40dcb1bd2a015a086a3247b5091bcecb15261684328856391b7402ab568ec6a50800186a250136e94c708034875a029613b841bc0d05b2924ce8376b9a21540b4048b45ad39a103e9b1736248a50743842d1cb0925cab58a29164001c73c1cc9146e5aa270038ea43120956e6d080748750a9126b3841c3885295b4a4e87369b15a204b40079c3cdd28b1203e20de6d6984901f3a434dd29081ca09658ab3740127562ceb412803c3a49d28db103e20ee9e5950841f39cd42b580924a096231740b8a5756ec32614848dbb1c51202bab71a94304b3894a074000,0x2fae5c719f14e496a680007587967c515aa39a015b9cd8452239dc84522026dbe79f1456ae86800f9638e3c515aba1a0026fd232db9c2038e79f724ea90d46034801e60e8411a465b738400ad38e9d96d0e10132c74c78b4a72534003cf8a2b54734131cfa9546782b301a4053b2da1c200f561306881386ba6e7721148800758596e77211488019e1c53925a9a01f48cb2e709f1456ae8691694e4a68002e596e772114880186bd3b2da1c205232cb9c2b9f0e56b48681f0b6e54868e736150880146ec8a50d232cb9c25d232db9c253b2da1c205232cb9c27c10d4a1b2b85aa2246d8dd6900975ac01b092136750cae8420ba29c92d4d0000db0c3a3b6547840030c3a3b65748407ab0983441e241a8d12df3d25c69942ca0f30148cb306ec3253929a2812f4a70c576800b4cf4971065ab283cc052cbb41a30cae5486b3d1c85a4092da01e60eac110035d37ab09834407540a823515c2a08d7983ab04400c30dcee6281102114a9c0da5b4673869d96d0e101d642a0d167583a094b129433ac4d01a5894a7983ab044028dd914a12e318b976534a20b4118c5c9b2ba5105a1eac260d1072a9830469196dce129d96d0e102114a9c0d89ba674523015442295381b65530a2c84a50428b9935c2000]
def c11_11 : Holds (lvl 8 11 5 GE L12 L11_11 B11_11 = true) := ⟨by decide +kernel⟩
theorem g11_11 : AllGood 8 70781333153792 15 11 L11_11 :=
  lvl_sound (by decide) geq g12 L11_11 B11_11 c11_11.out
noncomputable def B11_12 : List Nat := [0x5b5cb1d5a28ec49008db3cf2d5aa06cc9000378b9a304479b30a84405d72cf3cf3eea61159cc842f000059659659775308a4e6c2178001b3d5aa06cc905a631b82405cf2d605aacc900b3cf3cfba9875643210bc00165965dd4c3a921b085e005a631b82403de242acd11e80e6e110073a986045b6d72d698c6e09006c77c73d605aacc9001b6cf3d5a2ce849006db5a368b1241fb3586942a701bc59ac34b95200de5a368b1240005cbac75a631b82401c60ea4111c71c753ba861240071d62d8e84903d8d62e5ca9006f0c6b172854e03795aa06cc90000c30d76a9875b43210bc001865b54c3a921d885e015a28ec4907590a8344f3e04189d6e68d2702b8b54193128c46b634e13802cf810627ab95349c0e7341048c4a311d58ab84e0568a3b124000db0cf0d5aa06cc900076c30d5a28ec49000d34daa6116dcc842f00596d5308a4e7621781698c6e09004c74c73d605aacc9001b4cf3d5a2ce849004d35a368b12413b3582946a701bc59ac14bb5200de5a368b124001c71c753ba861240071d62d8e84903d8d60a5ee9006f0c6b052974e03795aa06cc9003cf8106b7529a349c07ab451d89240835bd14a9a4e568a3b12405416a8326251acd4869c271128d67442ae13ada681485000708b3a945e8c22e511e60eac1100,0x308d52a6ec9453203b4312c60e9e1872268114eb6c50800c3931408a576b28401c1280cba1d5b4218dd200a6d46a90003941ac822e308b406ae18730a814e26d650800c395840a731b628401c1a00bca955b421aa5e1410c86e9000e72494209659712a834e06d650802c395480ab327618405c1820bd2cb59421a9e61492c04e9000e38f0b2834e616c50801c385491ab327608403c01a0bd4adb14219ea614ad040e9001a6267d941a30aa0261da30ac81211374ce8a4602da16a59d2c8c0690078766c4b402845cd33a12818b68a596742b031a411752ce04286ada2a559c0850ee9165152a2c8000186982e58e99e189a38434d295e6000174cf3cf0ed2055c0d0004cf3cf0e4d0061d4aada100078e7c495323ad818b600b3e0a6991ed4c05b01f0caf340683652885679a043b129565068c2a80009961861d91bac8220016596587042a1348ed6708004c30e19d6684c82d25003871344c80a2e76d80385769ab42013944154b21d8b82b6b4615902400133c30ece4a1c1100b0eca1d641100ece255c112d65ca0d100aeb85740a931b6285650ec812815a71374ce8a4602d82151c2acca58615a33ca9c20bd4832da141e60003c70c30ec51d680d00071c71c3812509a74b6384001e1870ecb342476092802c38a926401537b6c01c3ab4d592081ca228a590c6c1d5b59b12d00a00079e18769430e0680387630eb4068076914ae0696b4e3086804f3c3aa05489b5942b187630a409cf8b9a674250316c108ae156472c30ad1a95ce1069e41952e08f30001861876724f420801876942f24080769432e60969344e6080471c3a285489359c2b197630a408e11d42a486d8e15953b204a01c5d4b3810a1ab606a5c1a10d4af3000618724a030e8756d0800c3831409a576b28409d9c4b88520061c09a04d3adb14203ed229c82500ed269d4e12ce25281d00f4c3b7628a09400ecda61c292dd8660e900ed1aa1c252dd8aa1252d1aa5ce103e1cd242c986965106e9216c542b2aca2a54590b7659a384b765a9484000,0x19df9dfa4615b0840134d76ab2781540ad7a7186b45400b0c768b29a51408c7895a6b014ae91856c21001c31e2569ac0500769a58b2141a8c9e0556cf1e182e69450a7186b45401c7a14b056841a6962c851aac9e05500137c71c78a695b014000c35ea2dd05950285916421a5704618691856c21002cb2e86d0196101a1c9285562a879155aac9e05500b0e9c61ad150ae14269885a4615b084062a87915685916421a7186b454000c30e96c118610032cba14b056840a2487615609a96405a5b046184021426988584695a0162569ac0508509a62168921d855a4615b08401a0a9640565a987215a6962c8501e95c11861895a6b014295c1186165a9872162569ac050068724a155a0a964056813947b520aac108d2b402b4d2c590a50ba3402ad02728f6a415581aac9e055000]
def c11_12 : Holds (lvl 8 11 5 GE L12 L11_12 B11_12 = true) := ⟨by decide +kernel⟩
theorem g11_12 : AllGood 8 70781333153792 15 11 L11_12 :=
  lvl_sound (by decide) geq g12 L11_12 B11_12 c11_12.out
theorem g11 : AllGood 8 70781333153792 15 11 L11 := allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (g11_0) g11_1) g11_2) g11_3) g11_4) g11_5) g11_6) g11_7) g11_8) g11_9) g11_10) g11_11) g11_12
noncomputable def B10_0 : List Nat := [0x15cb1d33c3a23019876541c00058e99e1d11848c3b2a0e00072cb0e88c25a1c5507000e38744612d0ea283809e79e84c25a1d490500013ce9963d11c0c83b2a0e00b1e88e2441d950700f44712c0e2a838a23896075141d42712c0ea482800273cb1e88e065c195070058f447122e0ca83807a23896701541c511c4b3828a0ea1389670524140006187465210cae823800c3a32980657411c01d194c3b28208e28ca61d950047509c4b3a2900a008e38e8c642195d085011c7463300cae842823a319876504214518cc3b2a010aa01987654320c00013ce9963d1418c83b2a0e00b1e8a0e441d950700f45072c0e2a838a28396075141d43072c0ea482800273cb1e8a0c65c195070058f450722e0ca83807a28396701541c5141cb3828a0ea1839670524140006187472410cae823800c3a39280657411c01d1c943b28208e28e4a1d95004750c1cb3a2900a007df7e8e442195d08500fbf472300cae84281fa39187650421451c8c3b2a010aa09187654320c0004e7963d1438c9832a0e00b1e8a1e44c1950700f450f2c602a838a28796305141d430f2c60a4828000c30e8e582095d04700187472d004ae823803a39687250411c51cb4392a008ea187963452014009a69d1cb040aba10a0134e8e5a0055d085027472d0e2a08428a396871540215412d0e2a8641800030c3a39608527411c0061d1cb40293a08e00e8e5a1d4810471472d0ea48023a861e590d4805001e79f472c10a2e842803cfa39680517421407d1cb43a88210a28e5a1d450085504b43a8a190600030c3a3960852741140061d1cb40293a08a00e8e5a1d4810451472d0ea48022a861e590d480300544b3a291808200237d33c3a8967452301040046fa6787512ce8a46020800237d33c3a89674523010400267875260430eca83803c3a93821076541c01d49c10b832a0e2a0a4c195d047540c9832ba10a003c3a98321076541c01d4c190b832a0e2a248c195d04754489832ba10a003a98721306541c544b1812ba08ea8963015742141512c60a4e823aa258c145d0851512c60a4e822aa259d148c04100011be99e1d44b3a2918082000b2c3a93026871541c0161d49c13038aa0e00ea4e099c05507150526eca0823aa064dd94108500161d4c193038aa0e00ea60c99c05507151246eca0823aa244dd941085001d4c393180aa0e2a258dc941047544b1b8a8210a0a89637520411d512c6ea208428a896375204115512ce8a46020800071c3a93026875141c00e1d49c1303a8a0e00ea4e099c14507150526eca8023aa064dd950085000e1d4c19303a8a0e00ea60c99c14507151246eca8023aa244dd950085001d4c3931828a0e2a258dc950047544b1b8aa010a0a89637524011d512c6ea280428a896375240115512ce8a460208006db6ea4c05a1d490500db752702c0ea48281ba938167052414549c0b3a2900aa81907654320c00db753062c0ea48281ba98316705241454c18b3a2900aa89107654320c037530e2c60a4828a987163452015512c0e2a864182a61c590d4805544b03a8a19062a61c590d4803544b3a291808200008df4cf0ea259d148c0410005961d49831438aa0e00b0ea4e1881c55070075270c4e02a838a82973650411d5032e6ca0842800b0ea60d881c55070075306c4e02a838a89273650411d5122e6ca0842800ea61d88c055071512ce64a0823aa259cc5410850544b39a90208ea896735104214544b39a90208aa89674523010400038e1d4983143a8a0e0070ea4e1881d45070075270c4e0a2838a82973654011d5032e6ca804280070ea60d881d45070075306c4e0a2838a89273654011d5122e6ca8042800ea61d88c145071512ce64a8023aa259cc5500850544b39a92008ea896735140214544b39a92008aa896745230104002ebaf5260c30ea482805d7a9386107524140bd49c30b82920a2a4e185d14805540cb832a1906005d7a9836107524140bd4c1b0b82920a2a60d85d148055448b832a1906017a98761305241454c3b09a2900aa89670154320c1530ec286a402aa259c1450c831530ec286a401aa259d148c041000038e1d49832c390a0e0070ea4e1941c85070075270cae042838a93865742101d5032e8ca604280070ea60d941c85070075306cae042838a98365742101d5122e8ca6042800ea61d94c085071530eca684203aa259d054c085054c3b2a19080ea896745130214544b3a291808aa89674523010400165975260cb0e2482802cba93865071241405d49c32b80920a2a4e195d04805540cba3281906002cba98365071241405d4c1b2b80920a2a60d95d048055448ba328190600ba98765301241454c3b29a0900aa89674150320c1530eca862402aa259d1440c831530eca862401aa259d148c0410000e38f5260cb0e4282801c7a93865072141403d49c32b810a0a2a4e195d08405540cba3298106001c7a98365072141403d4c1b2b810a0a2a60d95d084055448ba3298106007a98765302141454c3b29a1080aa89674153020c1530eca864202aa259d144c0831530eca864201aa259d148c041001530eca864200800]
def c10_0 : Holds (lvl 8 10 5 GE L11 L10_0 B10_0 = true) := ⟨by decide +kernel⟩
theorem g10_0 : AllGood 8 70781333153792 15 10 L10_0 :=
  lvl_sound (by decide) geq g11 L10_0 B10_0 c10_0.out
noncomputable def B10_1 : List Nat := [0x678df4cf0ea61d950c84090004f1be99e1d4c3b2a190812000278df4cf0ea61d950c840900046fa67861530cae842688007d33c309a86574213440099e184c532ba109a200f0c261d969084d1006130eca94426880987654321a45530eca8642048000278df4cf0ea61d950c840900046fa67861530c4e8a2688007d33c309a86274513440099e184c5313a289a200f0c261d8a9144d1006130ec494a26880987624351a45530eca86420480008df4cf0e826099d144d1000fa678752104ce8a26880133c3a98026745134401e1d4c39302289a200ea61c990144d11530e4c86a208aa61d950c840900026786330f4c86a407803c31984a6735203c018cc2531ba901e290e45a1d480f51848b43a921a003c31948a6735203c018ca4531ba901e2924c5a1d480f51c80b43a921a0031943a6875203c524c0b1ba901ea398160752434149302ce6a407a8e6059c1490d147302ce8a406a826059d148cb00078629314ce6a4078031498a6375203c54a18b43a901ea93016875243400629274d0ea4078a94816375203d52702c0ea48682a52059cd480f549c0b382921a2a4e059d1480d54840b3a29196000c50e69a1d480f153082c6ea407aa60c581d490d054c20b39a901ea98316705243454c18b3a2901aa98016745232c054c38b21a901ea98716305243454c38b1a2901aa98716045232c1530e2c86a406aa61c590148cb1530e2c86a405aa61d950c8409000013c6fa6787530eca864204800237d33c30a98267451344003e99e184d4133a289a2004cf0c262899d144d100786130e4d48a2688030987264a5134404c39321a8d22a98765432102400046fa67874130c4e8a2688007d33c3a9086274513440099e1d4c0313a289a200f0ea61d881144d1007530ec480a2688a987624351045530eca864204800133c319876a435203c01e18cc23539a901e00c6611a8dd480f14872c30ea407a8c25861d490d001e18ca43539a901e00c6521a8dd480f14926c30ea407a8e41861d490d0018ca1b543a901e2926184dd480f51cc3083a921a0a49861735203d4730c2e0a4868a3986174520354130c2e8a4658003c314986a735203c018a4c351ba901e2a50d861d480f549830c3a921a00314936a875203c54a4309ba901ea93861075243415290c2e6a407aa4e185c1490d15270c2e8a406aa42185d148cb00062872d50ea4078a98461375203d5306c20ea48682a61185cd480f54c1b0b82921a2a60d85d1480d54c030ba2919602a61d850d480f54c3b0982921a2a61d84d1480d54c3b082291960a987614352035530ec280a4658a98761435202d530eca8642048000237d33c3a098657421344003e99e1d48432ba109a2004cf0ea60195d084d100787530eca084268803a98765402134454c3b2a190822a98765432102400059618cc3b2a1d101e00b0c661195ce880f0063308ca6f44078a43965871203d4612cb0e2486800b0c652195ce880f0063290ca6f44078a49365871203d4720cb0e2486800c650d961e880f14930ca6e2407a8e61941c490d0524c32b98901ea39865701243451cc32ba0901aa09865741232c001618a4c32b9d101e00c526194de880f15286cb0e2407aa4c1961c490d0018a49b2c3d101e2a52194dc480f549c32838921a0a94865731203d5270cae024868a9386574120355210cae82465800314396587a203c54c2329b8901ea98365071243415308cae62407aa60d95c0490d15306cae82406aa60195d048cb01530eca862407aa61d94c0490d1530eca682406aa61d941048cb054c3b2a18901aa98765401232c54c3b2a189016a9876543210240000e386330eca865407801c3198465732a03c018cc2329b9501e290e5961c840f5184b2c390a1a001c3194865732a03c018ca4329b9501e2924d961c840f51c832c390a1a003194365872a03c524c329b9081ea39865072143414930cae64207a8e6195c0850d14730cae84206a826195d084cb0003862930cae65407803149865372a03c54a1b2c39081ea9306587214340062926cb0e54078a94865372103d5270ca0e428682a52195cc840f549c32b810a1a2a4e195d0840d548432ba10996000c50e5961ca80f15308ca6e4207aa60d941c850d054c232b99081ea98365702143454c1b2ba1081aa98065742132c054c3b2a19081ea98765302143454c3b29a1081aa98765042132c1530eca864206aa61d950084cb1530eca864205aa61d950c8409000454b3a291808200]
def c10_1 : Holds (lvl 8 10 5 GE L11 L10_1 B10_1 = true) := ⟨by decide +kernel⟩
theorem g10_1 : AllGood 8 70781333153792 15 10 L10_1 :=
  lvl_sound (by decide) geq g11 L10_1 B10_1 c10_1.out
noncomputable def B10_2 : List Nat := [0x670e37d33cea6195d0840d00046fa67873ce0001861861ce003e99f5270a4e8c20e804cfa98352746107407d4c3a91a3083a2a61d490d841d1d4c32ba1081a000237d33c39e70000c30c30e7001f4cfa9385674210740267d4c1ab3a1083a03ea61d58d0841d1530eac86420e8ea6195d0840d0004f3cf3cf3cd43b2a1908160009e79e79ea61c990d441b000db752864d0ea20c81ba94826375106454a41339a8832a93826745105c03753084c6ea20c8a98426735106553064ce8a20b82a61c990d441954c3931a2882e2a61c990d44171d4c32ba1081a00008df4cf0e79c00030c30c39c007d33ea4e195d0841d0099f5306cae8420e80fa98765342107454c3b2a19083a3a986574210340013cf3cf3cf350eca864205800279e79e7a98762435106c002ebd4a1b143a883205ea52188dd441915290c4e6a20caa4e189d1441700bd4c2311ba88322a61189cd441954c1b13a2882e0a987624351065530ec468a20b8a98762435105c7530cae8420680009e79e79e79a8765432102c0013cf3cf3d4c3b2a190836000b2ea50d961c84190175290ca6e420c8a9486573210655270cae8420b802ea61194dc841915308cae6420caa60d95d08417054c3b2a190832a98765342105c54c3b2a19082e3a986574210340013cf3cf3d44b3a291808200279e7a93865742105404f3d4c1b2ba1082a09ea61d94d084151530eca86420aaa61d950c8413001152ce8a460208ea5a1d4900451350eca864201800,0x18df4cf0c34a9865732103c4d43b2a19081a0009e37d33c39a8765432103400019e79e79cc3b2a51082e00030c30ce61d95008697003e9814a329c0d3b204c092594e069d900486cb3034ec92a6195cc840f00013c6fa6787350eca864206800033cf3cf3987624a5105c000618619cc3b12028d2e007d3029461385a764098124b09c2d3b20090d866169d9254c32b99081e0001c71cf0ea259d148c04100038f1c724082c70b4ec80077df924016385a7640269c9218b042d3b209ce61d9528841d0730eca80434ea6a1d950c840d0000679e7d4c39321a882e000c30ea61c990144d7001d4ba1341a88462a5e0990d44234d040b3a291b20a98726435108d35002ce8a46c89a871604523649530cae642078006db6ea5d09a0d442300db752f04c86a21181ba94826705138454a41339a88429a0816745236400db7530e4c86a21181ba98426705138454c21339a88429a80167452364037530e4c80a2708a987264351085350e2c08a46c82a61c990d441f1cc3b2a51083a0e61d9500869d4d43b2a19081a0000278df4cf0e6a1d950c840d0000679e79e730e4c94a20b8000c30c33987264051a5c00fa605282c70b4ec813024916385a76401218b4c2d3b24a9865732103c00038e39e1d44b3a291808200071e38e481184e169d9000efbf2480c270b4ec804d3924361085a764139cc3ab251083a0e61d5900869d4d43b2a19081a0000cf3cfa98762435105c001861d4c3b120289ae003a97462835108c54bc3121a88469a086174523641530ec486a211a6a0185d148d91350ec208a46c92a6195cc840f000baebd4ba3141a88460175ea5e1890d442302f5290c4e0a2708a9486273510853410c2e8a46c80175ea61d890d442302f5308c4e0a2708a9846273510853500c2e8a46c805ea61d890144e11530ec486a210a6a1d841148d9054c3b121a883e3987564a210741cc3ab2010d3a9a87654321034000038e39e1d44b3a291808200071e38e481194e069d9000efbf2480ca7034ec804d3924365081a764139cc3a9253083a0e61d4901869d4d43b2a19081a0000cf3cfa98765432105c001861d4c3b2a0109ae003a97465832108c54bc32a1908469a086574123641530eca864211a6a0195d048d91350eca08246c92a6195cc840f0005965d4ba32c19084600b2ea5e1950c84230175290cae042708a9486573210853410cae8246c800b2ea61d950c84230175308cae042708a9846573210853500cae8246c802ea61d950084e11530eca864210a6a1d941048d9054c3b2a19083e3987524a610741cc3a92030d3a9a876543210340000e38e3d18cc3b2a010a001c71e8e461d9500850038f472d0e2a80428279ea259d148c0410003984b438aa510a0c2461d95288510c1cb03ad20e0301987654a21442712c0eb4838213096875a41d530eca86420a80273a968752401141d4b43a8a010a3a9687524011c1350eca864202800]
def c10_2 : Holds (lvl 8 10 5 GE L11 L10_2 B10_2 = true) := ⟨by decide +kernel⟩
theorem g10_2 : AllGood 8 70781333153792 15 10 L10_2 :=
  lvl_sound (by decide) geq g11 L10_2 B10_2 c10_2.out
noncomputable def B10_3 : List Nat := [0x8618618738011be99e187350eca86420880008df4cf0c39a876543210440001861867530cae8420f800c33a8965742107c019d43b2ca1083e0ea1d9524841f504390a1b2cb6000278df4cf0e6a1d950c841100046fa67867530cae842068007d33c339a86574210940099e19cc532ba1084a00f0ce61d96908425006730eca94421283098617452a35350eca86420880008df4cf0cea6195d0480d000fa67875270ace8421280133c3a98356742109401e1d4c3ab1a1084a00ea61d590c842506130c2e8a546a6a1d950c8411000061861d01c10ba32cae0030e820c85d19657007270e2408cb4b89387124065a5c6130c2e8a5468000c32087a1436596401904250b9b2cb20821284dd96594d040b3a291ba0032048a173659641024509bb2cb29a8016745237404087430ecb2ca6a1c581148dd1350e2c80a46ea821c850d965b00004f1be99e1cd43b2a1908220008df4cf0cea6195d0840d000fa67867350ace8421280133c3398a56742109401e19cc3ab521084a00ce61d59288425061302ce8a546a6a1d950c841100011be99e19d4c32ba0901a001f4cf0ea4e195d0842500267875306cae84212803c3a98765342109401d4c3b2a19084a0c26059d14a8d4d43b2a1908220000c30c39308217465a5c0061c9c010ba32d2e00e4e1c841196971270e4280cb4b8c26059d14a8d000186410e3486cb2c80320841a736596410420d1bb2cb29a08617452374006409034e6cb2c820481a37659653500c2e8a46e80810c6a1d96594d43b082291ba26a1d850148dd504390a1b2cb6000277d33ea4e195d0841f0099f5306cae8420f80fa98765342107c54c3b2a19083ea98765432106c00165961d49c32ba1082e002cb0ea60d95d0841700587530eca68420b803a98765432105c4e7530cae842068002cb29876543a10640594c232b9d08320a61194de84194984293a0b53a00b29486573a106414a4329bd08329380527416a7405286cb0f420ca4e1d48105a9d1270ea4802d4eaa61d950c841b0000e38e1cd0432ba109ae001c70e6a0195d084d700387350eca08426b8039a8765402135c4e7530cae824068001c7298765431a0640394c232b98d0320a61194dc68194984293a30d3a007294865731a06414a4329b8d0329380527461a7405286cb0e340ca4e1d4811869d1270ea480c34eaa61d950c841b001152ce8a46020a0658c149d2851152ce8a46022800,0x5b5cb8e7008e39c239c9e38e689d90e10001d34cb1e7000f3cb1e7009e38e689d90e1000f3cb1e7009e38e68919ce1009e38e688d9d2102389a765432100c454bb2a1908068a9765432104c0001ae99e1ce00165961ce013c71cd1b3a94200165961ce013c71cd1abb142013c71cd193b2c2047314eca86420189a8765432100d152ce8a460298009742365865d14d8a196532748659509ce1a98326745109c012e8c6a50cab193a432ac84e70d4c1b13a2884e02498d5d21926457386a60d95d0842701d4b43a9200aa02595c90e1956724386499d50e13a9687524015404a391b2c328ea6c50d4c3931a2884e0947635286a61d88d144271530eca6842138ea5a1d4900550049b9232c326ea8c50d4c39321a884e0937645286a61d890d44271530eca8642138ea5a1d490055007530cae8420a800]
def c10_3 : Holds (lvl 8 10 5 GE L11 L10_3 B10_3 = true) := ⟨by decide +kernel⟩
theorem g10_3 : AllGood 8 70781333153792 15 10 L10_3 :=
  lvl_sound (by decide) geq g11 L10_3 B10_3 c10_3.out
noncomputable def B10_4 : List Nat := [0x2fbefbe99f34cea8708001e9a69a734a8ce7080079e79f34a6ce90804f1c734aec870813c7152eca86420d800037d33e78e2a5d950c841b000061b69cd31aba420099efbf2eb4c870801e9a728b4ce708079f28ad4e708461270a4e8c34e80398527461a7534cea8708000186ba734a6ce9080267befcbb52a1c2007a69ca352b9c201e7ca32d39c211849c293a30d3a00e6149d1869d4d2bb21c20001965967530cae8420a800b2e3a8936574120a40171d44bb29a0905208ea25d950c482913849c293a30d3a000b2e3a9836574120a40171d4c3b29a0905208ea61d950c48291181cc293a30d3a002ca61d950e84270530eca694213a699d50e1029836574a109d34c8ae70934c6ae9080001be99f3c7152eca86420d800030db4e698d5d21004cf7df975a6438400f4d3945a6738403cf9456a7384230938527416a7401cc293a0b53a9a67543840000c35d39a53674840133df7e5da950e1003d34e51a95ce100f3e51969ce108c24e149d05a9d00730a4e82d4ea695d90e10000c71c73a986574120540038f1d449b2ba108520078ea25d94d08429047512eca86421489c24e149d05a9d00038f1d4c1b2ba108520078ea61d94d08429047530eca86421488c0e6149d05a9d000e530eca8634138298765341a09d34cea870814c1b2ba0d04e9a64573849a635748400030c30c3a96587214300400267943a5498328be03ca1cea501945f050e75208ca2f8ea6195d0841f00061861d18410ba32cae000c30e80e085d1965700dcbad31a424bab51a4334c6ae908036287124e0cb4c81438920765a642e912460cb518050c24a1d96990ba1c94032d4605d0e482196a31d4c32ba1083e00030c30e40e085d196970006187261042e8cb4b805e5da94d2125d968d219a53674840171438297065a640a1c1483b2d321748293065a8c02860530ecb4c85d0ca60196a302e865210cb518ea6195d0841f00454b3a291808289a6745230114454b3a291808a8a967452301541043260cae943800,0x14cf0df7df598a7462301ac000f96196dd4c22b399085e00071c76d262995cc842f00467b6dd44aa3b08195a000db6d5da8e244902f00dacc3d321908560dda56284902f54c22b399085a0001f2c32d7a9846573210bc000e38eba4c52b399085e008cf5d7a8957461032b4001aebabb541c89205e01759876a43210ac1bb4c2d09205ea9846573210b400058e38e5d4c2ba31180d6000b2cb2e824a1d950c6100065a04b4392d18c208729306514a1ce82c604b513180071c71e68061d890d61000e3a48343909d2c209368217a5041ce28c605314b1808e30a9687524318412750cae8420292a5a1d48c05904d1c32b80920a49a6875103264454b3a29180ae0009db5c72e38a9674523015c00039e7971c9d432ba1080a00071c71d240a1d84e961001e99bb52c489205e04cddaa1644902f0e82460cb51319269a1d440c99000061863c73470cae024828000c32cb40928765a3184001a6aed271424817813576983a1240bc38a11834c52c64a9687523016400163c71854b43a9218c2002cb2e825a1c950c61009a7512c8ea20656813a8967451032b438a11834c52c64a96875230164000e38f340d0e2486b0804d3498765a3210bc09a4c3ab519085e2a619d148c06b38a11834c52c6004d6619d288c06b1530eac864217aa61d590c842d054c3b2a19085ea9876543210b43a091832d44c649a68751032640004679e59f2750cae842028000c31c39a38657012414001867d4c3ab21908560033ea61d950c842b047314ce8a4063489a867451302a5152ce8a4602b800273cf3e826099d144e10079f4130c4e8a270827281396075a41d2750cae842028001c73098217a6541c07a04c313d289c21026099e944e14c53b2a0109d2021c8e580569073a09b1052cc461d04c982966234c533a288194e00230c30e682059d094e1001873410c2e84a7080321839607a541c473470cae024828000c32819306574a1c01a48431398ad421242099cc56a14d43b2a189052024d8a1c56900738a1b1044ad461c50c982256a34d43b2a19084e009e30a986574213841274d0ea4802292a6195cc841904d1b43a88210a49a8657012364454bb2a19082e000]
def c10_4 : Holds (lvl 8 10 5 GE L11 L10_4 B10_4 = true) := ⟨by decide +kernel⟩
theorem g10_4 : AllGood 8 70781333153792 15 10 L10_4 :=
  lvl_sound (by decide) geq g11 L10_4 B10_4 c10_4.out
noncomputable def B10_5 : List Nat := [0x15cb7e33cf3cc69a5d6100b100005aebae79f512ae8c206568000b2cb2cba8957061432b4000e38e826c1052f4ac803cf3296485a7018412750cae84202a04d41ca5299d00046dae59e7c09a8394a533a0001cf3cb3e4ea195d0840500079639e652c90b4e030800b3cfa8967451032b40165d44b3828a195a03cc6965da100b10826410d2f4aca04d41ca5299d000119e7967c9d432ba1080a000c37143260895a8c01b8a1948432d46209cda812545f51bb22942000e79e79cd343a92008a003cf3e826189d144e101f4130cae8427083e4ea195d0840500079e1530cae8427080f0a9862745138447014e4c92a2748093a68752401149530cae6420c84a9862735106550a04e8680003b69967b4c3d2a190866001b0c30cf867213940a58c000e39e7bb42d1ca00946003cf2509471a386b4078b3cc192052c6094250c69e1ad4ac11bb5200d60001d71c73e54090c69e1ad00038e3972a048e3470d680071c7a14238697058400f26d02af4408280236481a79584826c1052f4ac8000cb6587a3940128c01ae912cf4a206568185cc902256a31bb4c2d09205e0032d2259c1468cad0311b8d2402cc69a836574210bc13470c4e02a838ea5a1d4900631152ce8a4602c8004c30c33e19e44c9029630003a658e826410d2f4ac80030d2255e9840cad006912ae0c3465689a3862701541d152ce8a4602c8001c73cf7689a3540128c0038e3c91b240d382c20073e54050ca9e1ad00e028470d2f4b089501472a386b4826410d2f4ac8003cf2501479a386b4078b3941ca052c6094050e69e1ad4ac31b95200d60196268dd004a31bb542c89205e26a1d94d0842f1d4b43a9200c600030c30e821c592548e900461949bb5200ac460a4dd850296234d1c31380aa0e000c33ea61d950c8433001c49bb0a052946224dda90054a34139b5024a8be0033ea25d950048eb018438b24a9552a9876243510c407d44bb0a0291d620658dd6900a9454b3a29180b20a9876543210c546ec8a508003984c0b3d2920a0f4098267a5138410e472c02b4839d04c98296623048c31bad2010a802416395a764454bb2a19083a000,0x572c71c30e1944a68dd0230001638e1870ca32546e8118002c73c38652a9137407c00078658e1c32d1489ba0462196a484dd02343295489ba03e0000cb1cf3e0864c195d287000186187261042f4ca838007821396075a41c4109cb03d2a0e865a21973047c000fb67963870ca25346e811800173cb1c3865192a37408c000e5965d04b3a0a9c166001c71e8259d0560cb3013c14b3a289854620a59d168c06343295489ba03e0004cf2c70e1968a44dd0230007963870cb52426e81180072cb39067415a82cc00e39c833a0ac516609e0a59d144c2a31052ce8b46031a194aa44dd01f000061cf3cc53b2a19080e003cf3cc59640a9d2330079f4c2b2046e9198273a875249160cc1d43a924b08668296745130a8c0006187412ec290a479800c33907614852acc13d1c3a924b086628e1d49245833414b3a2d180c60089a765432101d052eca863411882976543a108d0cb4432e608f80007db3cb1c3865129a37408c000b9e58e1c328c951ba04600072cb2ea419d054e0b3000e38f520ce82b0659808e2499d144c2a31124ce8b46031a194aa44dd01f000267963870cb45226e8118003cb1c3865a92137408c003965984b3a0ad41660071cc259d05628b3047124ce8a2615188926745a3018d0ca55226e80f800030e38e6a1d950c8407001e79e6c2b2054e919803cfa1659023748cc119c53a9248b0660e29d4925843344933a289854600030c3a9076148523cc0061984bb0a42956608ea0dd492584331506ea4922c19a2499d168c06300454bb2a19080e892765431a08c4493b2a1d0846865a21973047c00099e1befc4b290d39820e000b1db6e2589684dd0070036db66a4350d2e819807db374a9085162cc0d9ba54842b096629498e065d033432894d1ba0460002c75d78962a5137401c00baeb9a90c534ba06601f5e9d0e421584b302f4e87210a2c598a5268319740cd0ca32546e8118001e484d9421e90712426ca114e83a2a59d148c05f04b2c10d39820e874230961a58c43a1184b50ac68a9674523017c001e1a69c4b510ab9820e004d36cd49aa065d033009a66e91214a2c59813374890a5612cc52909c34ba066865a29137408c00269ae6a4d1432e819804d3a7489035612cc09d3a4481a8b166294860da5d033432d4909ba04600965a21873041d0e92604c34b1887493026a158d152ce8a4602f80039216305874a1c490b182d43a0e8a9765432107c12ca51426e803a1d0ca40596a310e865214ca31a2a5d950c841f012ca55026e803a1d0e480596a310e872414ca31a2a5d950c841f043a1d481328be000]
def c10_5 : Holds (lvl 8 10 5 GE L11 L10_5 B10_5 = true) := ⟨by decide +kernel⟩
theorem g10_5 : AllGood 8 70781333153792 15 10 L10_5 :=
  lvl_sound (by decide) geq g11 L10_5 B10_5 c10_5.out
noncomputable def B10_6 : List Nat := [0x14d77cf0c30d69d2420c58b30000f965961bad10cc2301e600071c73c3498a6573210d400061874f08ac652217800c35783a642910bc0c69004f22b5084d1e14249aad0003eb965961d4c232b99086a0001c71c352a71984603cc001861bab0c14d2185e0030d4a0da91c642f034a41039a8d421947580362ab4000e38e5bd22c8418b166002cb0e520d59e8842f00596490eac75221781926095e804e102cb238d4195a001c71d5daa0a450c2f003873506cae8241781aa6149d040e1054b3a0a9c15a00f0e04981164dea1044d33a291808a8296475a031841152ce6a28042a24990145cea11152ce8a46030800030cf05cb1cf0e04981164dea10002678e78626810af24d568003c73c37569821a430bc0058f134ce8a46022807576982a1430bc02c8a3b54195a8296475a03184000586186189a042bc9355a000b1cb0e521d58e8842f000e18ca02c39b155a00e6a1d94d0482f1152ce6a28042a24990145cea1000786186a6f01294c259800b3c3a7835642910bc01e1bad40c92301e600d261d968c84350af094c65221784d0215e49aad00059e1d4c3b2a19086a00352a81974603cc2942351b8c85e1940587362ab40164906acf5221787a489053162cc0b228ed50656802a45d194e0ad454b3a29180c20000c30c30e2458c149d285000186187032c6eb4084280030c2a6189d054e1006652eca9034118392761405a88d012e2c944a788003e73e789a67452301140018612904ce6a350827829465371a06401c1020d1bb2cb20e61da90144a35228c381a0e2865210cb51a269d950c48310001c61c7152ce6a2804280030c126099e944e1006712eca85421187413260a9588d152ec280a478808e249184c169d9100482c734aeca90865cc1000c30348627915a8407c3ca32995083200e25d1a8c144991152eca8642128038704a132659643a41cb05128c6a46287094201d298e45499454bb2a19084a07843920165a8d074eac9242188a46597384000,0xcf1bf054d2a2e813c6fc1534a8ba013c6fc1534a8ba03edaec552f02a80daec5530e2a82ee5530c2a8e5530a2c80daec5512e2a82ee5512c2a8e5512a2c82f054f2c2a9054f2a2c9054d2a2e8013c6fc1534a8ba03edaec552f02a80daec5530e2a82ee5530c2a8e5530a2c80daec5512e2a82ee5512c2a8e5512a2c82f054f2c2a9054f2a2c9054d2a2e803edaec552f02a80daec5530e2a82ee5530c2a8e5530a2c80daec5512e2a82ee5512c2a8e5512a2c82f054f2c2a9054f2a2c9054d2a2e80d530e8a4602480,0x31bedb8d4c293200f1bf0534ac2e804f1bf054d2a2e803cf3c1534a8ba041234a8bb048f2a2cb94d2c0b20e4912a2cc14d2b8b2414d2b0ba004f1bf054d2a2e803cf3c1534a8ba0411b4a8bb046f2a2cb94d2c0b20e4712a2cc14d2b8b2414d2b0ba013cf3b8d4c293204f3b9544a8b213c153ca8b241534a8ba0354c3a29180922a98746530144354c3a291809600,0x678df85a69217402c78ca01e9945008df6dc6a609590237e169a485d00b1c72708a65142807a65140854692176151e485975a8921641d522485985a79216485a692174008df6dc6a609590237e169a485d00b1c72708a65142807a6514085369217614de485975a8921641d4e2485985a79216485a6921740030c3619a8275400c361a9827540371a98265471a98256408296501760a5d405975a8921641ca61405985a79216485a69217409caa61d194c05105530e8ca06289821d0c86a55b0354c3a291809a00,0x477db729a8516401e71f6dca6a1459001e71f6dca6a14590238e375a98126408e375a891264239637a52849736a5284001c71da285e49501f6dca6a14590278e39736a5284097364528658dd14a1729a851640278e39746a52840974635286591cd4a1729a8516408da6a1d148c04b0d530e8a460259aa61d148c0530154c3a32980b600,0x12c77db759a821640072cb759a8216401c7759a812641f6dd66a085900237db752a1986407db752a189641f6dd4a86619001c74d3752a1986400b2cb728a9516402cb729a8516413973a456849734a5685d66a085900071c77289a516401c77298a516413973a456849734a5685d66a049900752419865d8906615679a8215419c906615769a82154759a8216400237db752a1986407db752a189641f6dd4a86619001c73cf752a1986400b2cb728a9516402cb729a851640f974a356849743a5685d66a085900071c77289a516401c77298a51640f974a356849743a5685d66a049900752319865d88c6615679a8215419c8c6615769a82154759a82164002c70c3759a821640030d9ca8661500dd8a866151d4a866190030d9ca8625500dd8a862551d4a862590759082165da420855672a1985419e420855762a19854752a198640072a9874653016c154c3a32818b62a9874653017c13b1cc3a29050ba18e61d14a805d154c3a32980be023693874520a174349c3a29500ba2a9874653017c0d530e8a4602a800]
def c10_6 : Holds (lvl 8 10 5 GE L11 L10_6 B10_6 = true) := ⟨by decide +kernel⟩
theorem g10_6 : AllGood 8 70781333153792 15 10 L10_6 :=
  lvl_sound (by decide) geq g11 L10_6 B10_6 c10_6.out
noncomputable def B10_7 : List Nat := [0x19df6dc6a254990071c7758a2916401df6dd628a459000b2cb759a1826402df6dcaa61459002c71c772895a16400b2cb62a9871540b72a98615472a9851640071c762a9871540772a98615472a9851640724985165c9261855678a29154189261c55768a29154758a2916400237db72a98516407db71a8952641f6dcaa61459009cf3d8aa61c5503dcaa618551caa614590071c762a9871540772a98615472a9851640728935165ca24d855678a2915418a24dc55768a29154758a29164008c30d86a25c9500dc6a258951c6a2549900b0c362a9871540372a98615472a9851640758029165da00a45562a98715419e00a45572a98615472a9851640278d42a1d09a4c65031d4c3a92009a5a987462301740d4730ea20846966a1d1840c9d0d530e8a4602b800,0x23c646b96b1426ec4803edb8d44a93200e38e3bac4950b200b96b1426ec482e5ac509bb12003bedb8d44a93200e38e3ab9d40b1200e3ab9c50b120e5530a2c80e4930a2c8ec4e708134a38862738a09451c4ac750e24803b13c1a04d28e2189e0e82514712b1d438920e3512a4c8004679ee5530a2c811ae5ac509bb1200fb6e3512a4c83edb954c28b2006186ae7502c480186ae7142c4838d44a9320e3300a4c86d2af4625081886957a812340c4ae7502c4801b4ad3989420621a569e048d0312b9c50b120e5530a2c80038e3b94d428b201e796af1462c480796af4702c483954c28b20163a8543a13498ca01d42a1e4990c650b1426ec482b1cc3892b530e8c4602e85a98736240174b1426ec4800e3b2d44b90218ca196a61c810c653954c28b2039449a8b2a4106e3492ce85203871a49674e3512a4c80c32870b4e04798810e069e5590d530e8a4602c800,0x19e37db75a98126400b1c71dca2a5459002df6dd66a049900031c30dca2a5459005df6dd6a60499001c71c71cea25d19408750038e750f28ca043a81d6a60499001c71c7728a951640171da9c250e054ad0d4f208702a569ca2a5459002c77691a054238b43b4d082a11c5a728a951640754981265d8960c4292710ec50a6214938a941cd885000233cf75a98126400c372a8915641f6dd6a60499002c71c7728a9516400f3cb1c18a50c561e99001e58e0c49262b0f4c8075a98126402cb1d5a5e90420cb100ead34e82106588759a81264072839516594924c421e9932d3ca10418d206529431087a64cb52e8410634875a981264000c70c3728a951640030c30c09a52068dd59000618604c930346eac8072a89156405c31d659ea0490c3100eb2d4f0248618875a981264071895206589526068dc19352bcc10a185206259481a37064d4b2f0428614875a9812640071d42a1d058e49d0b410e62492ce9425d2858e0b1013b1cc3a12850ae18090e4561e993053a4929c0d2023693870214a55c31021c0d4bab26a074321985a40d530e8a46030800,0x33c6dae5b39d4092a001edaece46350a80dae5b39d4092a33918d42a000658e4ec0b52280fb6bb3918d42a0058ef93b02d48a01638e4e152ac284ec0b52280996393854b28a016393854ab0a03b39d410aa339d4092a016393b02d48a03d33ca041a895a299e5020c54ad13854b28a00f4cf20906a2568a6790483152b44e152ac2833918d42a0004658e38e4e152ac2800186196ce75024a802e58e4c152ea28058e4c134ea2834509b92ace75024a8007b6bb3918d42a01e7b39509c2a0b96393054ba8a01639304d3a8a0ce46350a8036bb1ac54893a02a67231a85406739821558090e4561e990c049262b0f4c9c4ca601196a7000196393b02d48a006186ce75024a801861934d03a8a0061934853a8a0ce71424ab39d4092a003e1963934d03a8a0163934853a8a0ce46350a801b52c1c893a03a1a9624c49d01d31ac54893a02a0618372055a568e049d0310d2b50624e81899c8c6a15000b1d94e1d042a49513b02d48a00ecb50e820724e865a8741093274ca70e821524a809641d8c5659a7410382c432cd3a084196227605a914009c2259456204871a395643102438d49ab27312650a9849c0d530e8a46031800,0x8739397234e0ca480fb6eb53042c811861b8d4492b204e5c8d38329203edbad4c10b20daecf53042a82eed53042a8eb53042c83aa4c10b2ec93042ab3d4c10aa0ce93042abb54c10aa3ad4c10b20011861b8d4492b204e5c8d38329203edbad4c10b20daecf53042a82eed53042a8eb53042c83a9cc10b2ec73042ab3d4c10aa0ce73042abb54c10aa3ad4c10b20006186c31524ea80186c35124ea806e35124ca8e35124ac812b00ce24cac03390a534e0ca2813044ba8b254e0ca29234e0ca480e312a40cb8c4b102acf53042a830c4b902aed53042a8eb53042c83254c3a91809e00]
def c10_7 : Holds (lvl 8 10 5 GE L11 L10_7 B10_7 = true) := ⟨by decide +kernel⟩
theorem g10_7 : AllGood 8 70781333153792 15 10 L10_7 :=
  lvl_sound (by decide) geq g11 L10_7 B10_7 c10_7.out
noncomputable def B10_8 : List Nat := [0x298e38e9c49aa533a00269965c321cd2ba00596597126a94ce801e59708d52a6e80596ec3340a8471680b7691a054238b442ca351ba0003a638f126a94ce800e38e3c321cd2ba0038f08b46d2e80e3ba0c852b1945a01dd2442958ca2d1126a94ce800daebaf0c8734ae80714d2e8a4603088a967452301854b12e24c80099ec10e92744a308178921306574a1ce2cb12546814803da61cc12885570db043a49d128c206a87943052184f4cb30428614800033c31c33e09a51d680c610001e18e19f052c8eb40630800836a59476119668dd020da5501d0c30c35738a642910bc01186a470d48e321788e29a5d148c061000186186af074c852217801f0d4a0da91c642f0fc54b3a29180c20089536a47403e73e78921306574a1c0038e3a9d0849323c5a0071d4c6824991e2d04232cd1ba059ee4d43308a07580f72a61984503ac4232cd1ba0d0e8612542b198dd0262944ab0042a49b13a596ad432046e9168236a097415382b40165ab0d4811ba45a07daa41d054e0ad044a9b523a1072c8a2e9eca128e3506568746a9182053ac07b2c8238d4195a1d29a460814eb112a6d48e8313a184c0d2c65a749083162cc353a48418a956000,0x21ce4f18e38e3d284c310a0003e18638e1c01b3ca9520ca0009cb1c7746285103a9c400e3ba413288549d221d1a48694c1950b19404a0003e18638e1c01b3ca9520ca0008d71c7764283015a9c400e3bc213500ac9d2211da56848c1950b22c842000f861863c10323d2c98b200030c31e00992569cc590006186806d50a52e3a800c38791426a0356401c4b8a05311ab2100d9e14a6875401b3ca9520ca0005cb1d80d1e14a6875013b01424ad398b2631409587a2b4046c4108f4b262c984d01e1668ad0354842109bac273a15690284c4000d9658e38f0e0a642d294e8002c71c78075396124a740038f0b34e8c2064e8895a70164327544f0b22c8001659658f0272e8ca4151800b1e1ce485a941070ac292070f456a1d1a48694c1900058e39b0a482c3d15a0279836217a5041d0c408634f2ac806d84e5d21482a30b403a1acd15601c65caa0d5902b0e6b34c209058aa25d88d1443703d31cc0822952a5397612400173cf2c78319726540a8c00b8f06f24d4a20838516497830a2b508ed2b42460c8002c71cc5925e1428ad011c9c312d38820e826047a139564036c632e4b0815186181e54d28ab00e2f254ca7081587539a401682c5530eca86421b81da8e500614a951243b0aa0006186d52b08426e1a805da60502948dd93d324ac18095a00b6891425a03764ed492070a256818d1624869c213b124184d28e200b6802431597a64304124a89bd3263410952a78b40c9350ea2064c9d661a90c842b034a5400ab993279586234a10ac3d4c32a19085a000,0x86b8b9638e386eca42092751a80005d33cb1c3765210493a8d4000b9e38f0c528eb40630802c7826947a53018403c3124b81ad0c2209925cc294615139a30aa000265861861bb2908249d46a0002cb0c3864295017a38400e1c3492028b9d4200e091a68c5d4211052c8742e0b0a918560090004cf0c38649257a013840161c124b53a9884200e1a5081cd46a110528c6e142b0a89cd601100279d78679a5423108404e9c354ba29180c202e1a9e50c148610ed51286a043a8000f1c30c30dd9484124ea350000e3861c2314a88539c20070e25890054dea1007084d3426ae1088926431a0758546c4b2028001e7861c23492d3881c20070e10a5a95c4c2100712c8406e2b508892463071a58542e8b2068011c6bc3b4d292098420233e29a5d0940c6100f14cf28064a3087a689453201d400061861c24930a851bc20030e25098414e9e1007092c4346a0f088946213a0578547049220800fbe5c3d349082a1c201f1e29da480514e1007152ce04286b087a968521430d400db69c3d4b12a081c201b3e29e5891404e1007152ec08642b087a986543210d4016386f52d0a42861a800e1d0c05a8966110e086c5234b0a85e18c25003847301a652984403a1b4950ac2a27964084210dc1aa449613d4c32a19086a00784037a16592844021bd30ca942a279851642101ce9a454a13d344a29900ea080473a9651284ed51286a043a8a46985374000]
def c10_8 : Holds (lvl 8 10 5 GE L11 L10_8 B10_8 = true) := ⟨by decide +kernel⟩
theorem g10_8 : AllGood 8 70781333153792 15 10 L10_8 :=
  lvl_sound (by decide) geq g11 L10_8 B10_8 c10_8.out
theorem g10 : AllGood 8 70781333153792 15 10 L10 := allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (g10_0) g10_1) g10_2) g10_3) g10_4) g10_5) g10_6) g10_7) g10_8
noncomputable def B9_0 : List Nat := [0x18df4cf0e61d950c84030011be99e1cc3b2a1908060008df4cf0e61d950c8403000fa6786130cae8426480133c308965742132401e1843b2ca1099200c21d952484c9010eca864324a61d950c840300011be99e1cc3b2a190806001f4cf0c26189d144c90026786112c4e8a264803c308762945132401843b124a8992021d890d46494c3b2a1908060007d33c39082674513240099e1cc0133a2899200f0e61c981144c900730e4c80a264898726435102530eca8642018006db6e4c05a1d490700db72702c0ea48381b93816705241c49c0b3a2900e90816745231400db73062c0ea48381b98316705241c4c18b3a2900e98016745231403730e2c60a483898716345201d30e2c08a4628261c590d48074c38b202918a261c590d48054c3b2a19080600008df4cf0e61d950c8403000fa67861304ce8a26480133c308926745132401e1843934a2899200c21c992544c9010e4c86a324a61d950c84030003e99e1c84313a28992004cf0e60189d144c90078730ec408a2648039876240513244c3b121a881298765432100c002ebaf260c30ea483805d793861075241c0bc9c30b82920e24e185d1480748430ba2918a005d798361075241c0bcc1b0b82920e260d85d148074c030ba2918a01798761305241c4c3b09a2900e987610452314130ec286a403a61d850148c5130ec286a402a61d950c84030000fa6787210cae8426480133c398065742132401e1cc3b2821099200e61d950084c9130eca864204a61d950c84030005965c9832c38920e00b2e4e1941c4907017270cae02483893865741201d210cae82462800b2e60d941c4907017306cae02483898365741201d300cae82462802e61d94c04907130eca682403a61d941048c504c3b2a18900e9876540123144c3b2a18900a98765432100c00038e3c9832c390a0e0071e4e1941c850700f270cae04283893865742101d210cae8426280071e60d941c850700f306cae04283898365742101d300cae84262801e61d94c08507130eca684203a61d941084c504c3b2a19080e9876540213144c3b2a19080a98765432100c004c3b2a19080200,0xa6786fbf306a4e8c2088007c32cb983567421044003c60718dcc29b93200a22614dd8900514c1933a2881e0007c32cb983657421044003c60718bcc2b993200a22615cd8900514c1b13a2881e00078c0e30b9857426301444c2ba31180a298365742103c011c71cc13a329809a02339687524011c44b3a291808a001b5cb1e38c001c71c78c00f2e618dd49005101730ce6a48028898674523014472d0ea480238008e38e38e259d148c0450011c71c730ce84a602680139875234610444c3ab1a1082298726345103c130eca684208a61d88d1440f130eca6842078e5a1d490047000471c71c712ce8a460228008e38e3986745230134007cc3a921b0822261d590c84114c39321a881e098765432104530ec486a207898765432103c72d0ea480238008e38e3987654321004011c730e4c86a2068239876243510344c3b2a19081a98765432102c0112eca8642008e6195d08407112eca864202800,0xa67be18619cc32ba108260007cb2cb0ce2595d0841500038e387306ace8420a80030c391230657483c00604d06a2e927802683157493d1202ce8a4688001f2cb2c3389567421054000e38e1cc1b2ba1082a000c30e084c195d24f0018131c28ba49e0098e055d24f44830ba291a200071c798365742104c016587306cae84207802ca1d950e440f050eca6922078e19d14a4051000e387306cae82407801ca1d950c640f050eca6832078e19d14824510130eca864200a058c149d247112ce8a460238006d72c70e058c149d24700079638662520cae907800b1c331209657483c00e506cae92207828365741903d12ce8a460238000c30c3987654321004001861cc3b29a1081e0030e61d94d0480f00712e2c08a468889761045234502c60a4e9238000c30cd8a6145d0130098670ecb28420a803987563421054413018aba49e8971604523440098670ead28420a803987653421054413180aba49e89761045234404c3b29a108263857462901441c2ba31048a289674523011c00018618730eca86420080030c398765432103c0061cc3b2a18901e00e25c590148d1112ec280a468a058c149d24700018619b14c0aba02600f0ce1d9524841500730eac86420a882603517493d12e2c80a468800f0ce1d5924841500730eca86420a882630517493d12ec280a4688098765432104c70ae84d2028838574260914512ce8a460238000c38e39876543210040119cc32ba1080e0e6195d0480748390a1b2c1a00330861745291c1840b3a2948e987654321034112eca864204800]
def c9_0 : Holds (lvl 8 9 5 GE L10 L9_0 B9_0 = true) := ⟨by decide +kernel⟩
theorem g9_0 : AllGood 8 70781333153792 15 9 L9_0 :=
  lvl_sound (by decide) geq g10 L9_0 B9_0 c9_0.out
noncomputable def B9_1 : List Nat := [0x31bedae58f30eca86420b800237db5cb1e61d950c841700011bedae58f30eca86420b8001b5cb1e4861c1194db002e58f2502e08ca6d802c792871046536c03c943b020a9b624a1d81144db48c3b02291b200172c798217046536c0163cc13882329b601e609d81054db1304ec08a26da605d81148d900163cc39082329b601e61c981054db130e4c08a26da61c581148d9003cc3b1020a9b6261d881144db4c3b082291b2098765042136d30eca08246c898765042136530eca86420b8000237db5cb1e61d950c841700036b963c90c3a0329b6005cb1e4a05d0194db0058f250e280ca6d80792876401536c4943b20289b6918764052364002e58f3042e80ca6d802c798271406536c03cc13b200a9b62609d90144db4c0bb20291b2002c798721406536c03cc393200a9b6261c990144db4c38b20291b200798762401536c4c3b120289b6987614052364130eca80426da61d950048d9130eca80426ca61d950c84170000dae58f2430e86ca0d80172c792817436506c0163c9438a1b283601e4a1d90c541b1250ec86a20da461d90d4819000b963cc10ba1b283600b1e609c50d941b00f304ec862a0d898276435106d302ec86a40c800b1e61c850d941b00f30e4c862a0d898726435106d30e2c86a40c801e61d890c541b130ec486a20da61d850d481904c3b2a1908369876543120644c3b2a19083298765432105c000d30e8a4602180,0x5f6d72c71e30001df6d72ca61d90d441b00046fb6b971c4bb2a1908320001e38e38c861d90164db00038f30a4e68c21180798572346108c4c2bb1a1084698276345108400f30ea468c211898756342108d30e4c68a2108261d94d084234c3b11a28842261d94d0842114c3b21a8836000237db5cb8e25d950c84190000f1c71c6430ec08b26d8001c798527436108c03cc2b921b08462615d90c84234c13b21a884200798752436108c4c3ab2190846987264351084130eca864211a61d890d4421130eca8642108a61d90d441b000471c71c72d0e8a460218008e38e609d90d441f011c730e4c86a20f82398762435107c4c3b2a19083e9876543210740034c3a291808629874653012434c3a291808a00,0xc6fb6b963c4bb2a1908360002c77db5e61d950c84290000618658f2d0e8a460218007db5c7287654391084143b2a18c84289765432106c00058e38e270a480ed3180713582407698c09a94203b4c69876543210a4002658f30cae684213802c798675342109c03cc2bb1a0904a2615d8d0842509c29203b4c6002c798765342109c03cc3ab1a0904a261d58d0842509ac1203b4c60079876534120944c3b29a1084a13528407698c042eca81306f8a1d950e4421050eca863210a25d950c841b00000618658f2d0e8a460218007db5c7287653491084143b29a0c84289765432106c00058e38f122ec80a47180789716405238c44bb0a0291c69876543210a4001e58f30cae864213802c798675432109c03cc2bb218904a2615d90c8425448bb20291c6002c798765432109c03cc3ab218904a261d590c842544b8b20291c60079876543120944c3b2a19084a89761405238c042eca09306f8a1d94d24421050eca683210a25d950c841b00001861872410eca862480030c39280765431240061c943832a189208e396874523010c0006cb0f24286048658972143024caf30428606819661c850c0932cbc10a181a19661c850c0d4c3b2a19083e008ca61d194c0490530e8ca0624981d0c86614d034c3a291808e00,0x8edae59718003c636b971bf128c6a4e80003c636b971bf126c8a4e8003efbefbf0d2e8a460228007df7df89674523011400fbf128c6a4e83f128a6c4e912846cae8000e38e3c600dae594c3b21a883e008df7df89423657400b47652198308c23b2c0c9184606572831949c08ed0a32461181949e0c65270642cb20f0938a61d90d441f0011befbf12648cae80168eca5230611847658912308c0cae4703293811da16448c23032939c0ca4e0c859425e12714c3b21a883e007da25d148c0450d30e8a460229e61950c840b014c3a329809a00]
def c9_1 : Holds (lvl 8 9 5 GE L10 L9_1 B9_1 = true) := ⟨by decide +kernel⟩
theorem g9_1 : AllGood 8 70781333153792 15 9 L9_1 :=
  lvl_sound (by decide) geq g10 L9_1 B9_1 c9_1.out
noncomputable def B9_2 : List Nat := [0x8e5965965bcc21b29009a0001c71c71de610d94084d000daebaef30ca86420f801b5dd9660850c0d0001861963c34ba291808e00030cb1e259d148c0470036ba6eca42701293876521389049cf30ca86420f800071d34dd0e6081944d00165966cb0e432815802cb3568721940ac099c3b2ca10856261d94d0482b3b2909c04a4e00071c73658721490ac00e39ab4390a485604ce1d9650482b130eca6842159d9484e241270013a4c183289a67438095214433a4184a90a27659821430340001861963c34ba291808e00030cb1e259d148c0470036b9eeca43061293876521839049cf30ca86420f800071cf3dd0e6009944d00165972ad0e426815802cb9658721340ac079c3b2a490856261d950c482b3b290c184a4e00071c79568721430ac00e3cb2c390a185603ce1d9524482b130eca8642159d94860e41270013a4c01b289a67438905214433a41c8290a276598214303400061861cc3b2a190802000c30e484c195d20f0018702460cae9278238e1a5d148c0470001861c891832ba41e0030e084c195d24f03efc4b3a291808e009658721430050e8d260a423887496305211cecb3042860f800729874653013414c3a328189a39865742104c11b1c3a29048a218e1d14a40511cc32ba1082601f683745209144341ba29480a239865742104c0f30ca864206800,0x636d71c71de61950c84210000e38e38f052e8ca60248001db5dd1a60854c0d2c4bb20091c60000c30c71e019d0964c490005b6bbb24c101a89a59876432108c001638e38cc3b21a904a002cb1e5e1590048ed00f2f0ca8024768764982035134b30ec8642118001c71c15e0da5085100e0ae70d2842883548720961acec930406a2680072548730961ac32b9c04a10a29875643210b40caf06128428a61d950c842d0e8d3042a6069625d90048e30000f9e7963c14ba329809200030c70e019d0964c490036b8ea30ec6924128581763029494f30ca864210800233cb1c1661c990c550058e0b2f04c862a82336087154921d052e8ca60248001c765978204315432cc390218aa6598720431ac0329c3882490e7465891230443a342c89182221365048799c003e1861c829b93420aa0030e415cc9a105500660d0e2b284387e019d0964c49000586d2af042680a8695872134054d2b0e4268158063587129401cec8b12064288764859032144462ca12f09380237d425d09a0c55031cc3a92008e5987462301440d270ea208439625d1840c910f30ca864207800,0x16d72c71c373012495689400099e38e1ba93488421aa00172c786974523011c03bb44a29900aa7385649120940005861861ba93488421aa000b1c379685214305403c4b39a8a010e783514062994001e1861bc310ac9821e006c70dda08d50424f00672ecb08241786dd49a44210d500058e1cc3b2a19085e00365823741093c2ef2d0a42860a802da1485e4c10f3b44a29900aa0738495602154f30ca864212800030c30c386130527491c00061861c0b1bac8210e001c350974163824438b2c4a118221437209568b4001f19f1c34ba291808e005e372865341903c01b011c0aba49e1659e0490c1140493238a9d60764839052144c8b02e412768000df0df89673514021c00586ad2e82106488746859132044ca900e63256807de0984c1650f0e624c130a87a240850d95eb00367ba432994881e00da55e0490c0f0f30ca86420a80365283107493c293438c9a0228796240513ac0c4b0e3268079e61950c841503821c4b290a21986504273b444bb2a190856000,0x299e7c6017191bf0c926a4e801e58f1811bf0cb2486e811bf0cb2468e83edbc2c921b20dc3ac921b2432c921ba00165871811bf0c926a4e811bf0c9264ae83edbc249a9320dc3a49a93243249a93a00ba68eca433061080f47652918308423b294c081be02d1d960648c2108ecb122461091d94a6040df023b2c90c183e00,0xc6fb6e72b080c80fb6bb1cc3a02a036bb1cbc202a0bb9cb4202a39cac203200fb6bb1cc3a02a036bb1cbc202a0bb9cb4202a39cac2032024c3b29180ae0,0x31bedb9cac2032006186e72b080c80186c7128e0a806e7128c0a8e7128a0c803edaec130e86a80daec72f080a82ee72d080a8e72b080c80930eca4602b9061d9480e590930eca4602c80,0x438c6d763897405407db5d9261c0d501b5d925e00d505e149a50dd2189650dd000c36d76498703540174d4e25d81104d8e25d41118e25d01500348976523016424c3b29180b249876523017408430eca072d80,0x8718ba6a7300ec8811bf0d2a486e83edbc4a921b20dc3ca921b2434a921ba011bedaee65308ac80267a2cc03b1a07aa4c03b1a29cc03b2203edbc4a921b20dc3ca921b2434a921ba08ecb243061480]
def c9_2 : Holds (lvl 8 9 5 GE L10 L9_2 B9_2 = true) := ⟨by decide +kernel⟩
theorem g9_2 : AllGood 8 70781333153792 15 9 L9_2 :=
  lvl_sound (by decide) geq g10 L9_2 B9_2 c9_2.out
theorem g9 : AllGood 8 70781333153792 15 9 L9 := allGood_append (allGood_append (g9_0) g9_1) g9_2
noncomputable def B8_0 : List Nat := [0x533c37df08657421328007cb2c3086274513280071c38026745132806db068752431281b068725431288207654312a041d950c860007cb2c3082674513280071c38062745132805d70678524312817067825431288270654312a05c1950c8600071c38065742132802cb067452831280b067425831288274650312a05d1940c86001c70674523812807067425381288274653012a05d194c0860219d148c042006d72c78674523010800f2c70287654312802c70278654312807027465831280274653812a19d148c04200030c38607254312800c38670254312803867425031288674253012a19d148c042004d30765842132813076284513288726045132a181c550c86013072684513288762045132a19c0550c8608765042132a19d0540c86219d054c0868674523010800030c38607524312800c38670524312803867452031288674523012a19d148c042003cf076548213280f076248513288726405132a181d450c8600f072648513288762405132a19c1450c8608765402132a19d1440c86219d144c08686745230108000c30765432182803076243518288726435102a1c590d4806003072643518288762435102a1d850d480608765432102a1d950c480621d950c840686745230108021d950c840200,0x5f6d72c787654321038007db5cb1e1d950c840e0007db5cb1e1d950c840e00132c78217046535802c78271046535807827604153588276045135a05d81148d2002c78721046535807872604153588726045135a1c581148d2007876204153588762045135a1d841148d208765042135a1d941048d221d941084d2876543210380007db5cb1e1d950c840e000f2c78217406535802c78271406535807827640153588276405135a05d90148d2002c78721406535807872640153588726405135a1c590148d2007876240153588762405135a1d850148d208765402135a1d950048d221d950084d28765432103800030c38217436505800c38271436505803827643150588276435105a05d90d4812000c38721436505803872643150588726435105a1c590d4812003876243150588762435105a1d850d481208765432105a1d950c481221d950c84128765432103800687452301080,0x5b5cb1c77c001db5cb28764351058007db5cb7de1950c841200077df7c85d90160d6001c0995cc61220c58a015d22872634510880c49a015d228762345108887653421088a1d90d44160007db5cb7de1950c841200077df7c85d81160d6001c0994dc61220c588215d22872643510880c498215d228762435108887654321088a1d90d4416001f7df7e19d148c042007df872643510781f876243510788765432107a1d950c841a0068745230108a1d194c04a1e1950c840600,0x5b5cb1c370214365858006d72c778654321058000c30c38674523010800b1c31372406588813274065889c0850d961600030c32487306517801c33765842109803875634210986c4dc9019622001c33756842109803876534210985c4c9d019622010e1c81945e2765438108827654318089e1950c84160000c30c38674523010800b1c31372046588813270465889c0850d961600030c32487036517801c33765482109803875643210986c4dc8119622001c33756482109803876543210985c4c9c119622010e1c09945e2765348108827653418089e1950c841600030df7e19d148c042007ca1d194c04a0a1d1940c4a6043218757800d95e0850c0a1961c850c0a876543210781e1950c840a00,0x533c37c00df1f6db6e1d950c842a0001c71df01f6d34dd9492040d6001f6cf3dd94a1040d6006dda150c84061e1950c840668745230168000c30df01f6d75dd950860c16001f6cb2dd960850c16006d9e150c84061a1d50c8406687543210680174d194861cc2203d194a05cc220a1d194c05e02d195c608c221195e048c22287465301780a1d90d441e00,0x533c30c350842673198007db7db23754861098003cb1c35420861379800f0dca190d440a1c9180e144a6310258478800b7cb7286435102803dca1194c04a1d92080d44a6312085748864578123088004d75d3524803761980035c37246038512803dd18a1440ca1c1892144ca61302748588687452301880076c77062485132804c77648203512803658720431986852731049868572134099a1d148c0621915e048c22000cb658274013981d081944e0a654873012881c190960c4a613204758886875432108800,0x5f6d74cf0e1d950c842e0006d74cf0c21d95084f200174cf0c1e195084f2004cf0c1da15084f200f0c1d961084f200c1d952084f201d950c8632876543210b80006d74cf0e01d95084f200174cf0e1c195084f2004cf0e1d815084f200f0e1d941084f200e1d950084f221d950c8432876543210b800121d948c04e0]
def c8_0 : Holds (lvl 8 8 4 GE L9 L8_0 B8_0 = true) := ⟨by decide +kernel⟩
theorem g8_0 : AllGood 8 70781333153792 15 8 L8_0 :=
  lvl_sound (by decide) geq g9 L8_0 B8_0 c8_0.out
noncomputable def B8_1 : List Nat := [0x5f6d74cf0de1950c84320000c30c30e1d94850c0e00030c3452876103a800c3458276103a803458726103a8458762103aa01950c49f60006d74cf0e11d948c04e00174cf524876103a804cf528476103a80f528746103a8528764103aa1d950c843600121d948c04e41765203848487652301480,0x437c5d33cf3da1d50c84360006d74cf3dd21948c05200174cf3de11948c052004cf652487103680f652847103686528741036a1d950c843a0000c35d33e1d94850c0e00133d194a1c40da03d19609c40da11961c840da452876103a8003478652301484876523014921d948c05a0421765038580,0x5f6d76284731540287654301b8]
def c8_1 : Holds (lvl 8 8 4 GE L9 L8_1 B8_1 = true) := ⟨by decide +kernel⟩
theorem g8_1 : AllGood 8 70781333153792 15 8 L8_1 :=
  lvl_sound (by decide) geq g9 L8_1 B8_1 c8_1.out
theorem g8 : AllGood 8 70781333153792 15 8 L8 := allGood_append (g8_0) g8_1
noncomputable def B7_0 : List Nat := [0x5b5cb1dd950c8406006d72c77654321018006d72c7765432101800b1c195d084ce01c189d144ce1c981144ce716045232801c099d144ce1d881144ce76104523281d941084ce76504123287650421329d950c84060006d72c7765432101800b1c1951c84ce01c1891d44ce1c990144ce716405232801c0991d44ce1d890144ce76140523281d950084ce76540123287654021329d950c840600030c1950c85ce00c1890d45ce1c990d440e716435202800c0990d45ce1d890d440e76143520281d950c840e76543120287654321029d950c84060076543210080,0x575d34dd88d14416005cf3dd890d44160030d95085cc0e06c9d194c04e19d148c04a006d33db67452301280032cb657214303802dd94d084161d950c841627465301380071db765432100801d9491c40ce1949d040ce7654321048067543210089d90d440e19d50c840a00,0x5b5d33c37654321068005d33c307654213780133c3067542137803c306574213780306547213780654321779d950c841a0005d33c370654213780133c3760542137803c376504213780376540213787654321079d950c841a0011d948c0460,0x5b5d33c36754321078000c30c376521430180030d149d840d200d15c9840d2115d8840d27054312688005d33c374652301180133d491d840d203d49d1840d2149d9040d27654321088011d948c046416520372847652301280,0x436c4cf3cf5764321088005d33cf64752301280133cf674523012803d9491c40ca1949d040ca5437601288000c32cb765214301800b46527103284657210329149d840d2003467523012847652301295d90c8412046521730380,0x5b5d33cb1dd950c84260002765430168]
def c7_0 : Holds (lvl 8 7 4 GE L8 L7_0 B7_0 = true) := ⟨by decide +kernel⟩
theorem g7_0 : AllGood 8 70781333153792 15 7 L7_0 :=
  lvl_sound (by decide) geq g8 L7_0 B7_0 c7_0.out
theorem g7 : AllGood 8 70781333153792 15 7 L7 := g7_0
noncomputable def B6_0 : List Nat := [0x15d74d360154323002e79ec0a286460030d850d480c0c8a460220133c36452301100596c82a064602d91440c8c32a1890199148c0440038ec82a604601d9144c08c32a1908199148c044032a1908080,0x574cf0d950c84140099e1832a109b803c3056421370060a8c426e0150c859cca86420a00133c36054213700786ca08426e00d950084dc32a190839950c8414008ca460220,0x574cf0d590c841c001861b290a180800d50d8048c2a3180919099440e40038e1b2291808801d0d58048c21b280919950c84240232918089410c498c2b21908180,0x15d33cb1d950c842c00132a180a8]
def c6_0 : Holds (lvl 8 6 3 GE L7 L6_0 B6_0 = true) := ⟨by decide +kernel⟩
theorem g6_0 : AllGood 8 70781333153792 15 6 L6_0 :=
  lvl_sound (by decide) geq g7 L6_0 B6_0 c6_0.out
theorem g6 : AllGood 8 70781333153792 15 6 L6 := g6_0
noncomputable def B5_0 : List Nat := [0x533c3543210600b0c15084e803045213a010c856950c84180070d41084e803540213a150c842950c8418054321020,0x4b1c3421530a0030d50c8408114c840909440e801c3452130205241302452301a05214302453210a10c148680,0x533cb1d50c843800950c058]
def c5_0 : Holds (lvl 8 5 2 GE L6 L5_0 B5_0 = true) := ⟨by decide +kernel⟩
theorem g5_0 : AllGood 8 70781333153792 15 5 L5_0 :=
  lvl_sound (by decide) geq g6 L5_0 B5_0 c5_0.out
theorem g5 : AllGood 8 70781333153792 15 5 L5 := g5_0
noncomputable def B4_0 : List Nat := [0x11c313420600cc5081842301200d0c481843210642301204321020,0x4f2c743210a0090c048]
def c4_0 : Holds (lvl 8 4 2 GE L5 L4_0 B4_0 = true) := ⟨by decide +kernel⟩
theorem g4_0 : AllGood 8 70781333153792 15 4 L4_0 :=
  lvl_sound (by decide) geq g5 L4_0 B4_0 c4_0.out
theorem g4 : AllGood 8 70781333153792 15 4 L4 := g4_0
noncomputable def B3_0 : List Nat := [0x12c73210c064208]
def c3_0 : Holds (lvl 8 3 1 GE L4 L3_0 B3_0 = true) := ⟨by decide +kernel⟩
theorem g3_0 : AllGood 8 70781333153792 15 3 L3_0 :=
  lvl_sound (by decide) geq g4 L3_0 B3_0 c3_0.out
theorem g3 : AllGood 8 70781333153792 15 3 L3 := g3_0
noncomputable def B2_0 : List Nat := [0x4320182108]
def c2_0 : Holds (lvl 8 2 0 GE L3 L2_0 B2_0 = true) := ⟨by decide +kernel⟩
theorem g2_0 : AllGood 8 70781333153792 15 2 L2_0 :=
  lvl_sound (by decide) geq g3 L2_0 B2_0 c2_0.out
theorem g2 : AllGood 8 70781333153792 15 2 L2 := g2_0
noncomputable def B1_0 : List Nat := [0x442]
def c1_0 : Holds (lvl 8 1 0 GE L2 L1_0 B1_0 = true) := ⟨by decide +kernel⟩
theorem g1_0 : AllGood 8 70781333153792 15 1 L1_0 :=
  lvl_sound (by decide) geq g2 L1_0 B1_0 c1_0.out
theorem g1 : AllGood 8 70781333153792 15 1 L1 := g1_0
noncomputable def B0_0 : List Nat := [0x42]
def c0_0 : Holds (lvl 8 0 0 GE L1 L0_0 B0_0 = true) := ⟨by decide +kernel⟩
theorem g0_0 : AllGood 8 70781333153792 15 0 L0_0 :=
  lvl_sound (by decide) geq g1 L0_0 B0_0 c0_0.out
theorem g0 : AllGood 8 70781333153792 15 0 L0 := g0_0
end Dc
end OMA.E1182SecondEight

open SimpleGraph

-- Convert the checked upper-triangular mask into the required graph copy.
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H1_R1.H4 := by
  intro C ht
  obtain ⟨f, hf⟩ := OMA.E1182SecondEight.found_of OMA.E1182SecondEight.Dc.g0 C ht
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro i j hij
  refine ⟨f.injective.ne hij.1, ?_⟩
  rcases lt_or_gt_of_ne hij.1 with hlt | hgt
  · apply hf i j hlt
    simpa only [min_eq_left hlt.le, max_eq_right hlt.le] using hij.2
  · intro e
    apply hf j i hgt _ e.symm
    simpa only [min_eq_right hgt.le, max_eq_left hgt.le] using hij.2
