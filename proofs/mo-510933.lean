import OMAStatements.S_mo_510933
-- Earlier numerical-example statement by @zarnab222-dev, https://github.com/lefttosolve2/open-math-agents/pull/101124

namespace OMA.S_mo_510933

open Finset

noncomputable section

/- The signs observation is due to Tito Piezas III (https://mathoverflow.net/a/511023).
The positive bound is the LPS conjecture, https://doi.org/10.1090/S0025-5718-1967-0222008-0.
We prove both directions of the sign reductions and give a separate construction. -/

private theorem retag {n k : ℕ} {a b : Slots n → Bool} {x y : Slots n → ℤ}
    (hx : equation k a x) (hy : ∀ i, y i ≠ 0)
    (h : ∀ i, term k b y i = term k a x i) : equation k b y := by
  unfold equation
  rw [funext h]
  exact ⟨hy, hx.2⟩

private theorem even_signs {k n : ℕ} (he : Even k) :
    signed k n ↔ positive k (@givenSplit n) := by
  constructor
  · rintro ⟨x,hx⟩
    have hp (i) := abs_pos.mpr (hx.1 i)
    refine ⟨fun i => |x i|, hp, retag hx (fun i => (hp i).ne') ?_⟩
    intro i
    simp only [term, he.pow_abs]
  · rintro ⟨x,_,hx⟩
    exact ⟨x,hx⟩

private theorem odd_signs {k n : ℕ} (ho : Odd k) :
    signed k n ↔ ∃ side : Slots n → Bool, positive k side := by
  constructor
  · rintro ⟨x,hx⟩
    have hp (i) := abs_pos.mpr (hx.1 i)
    refine ⟨fun i => if x i < 0 then !(givenSplit i) else givenSplit i,
      fun i => |x i|, hp, retag hx (fun i => (hp i).ne') ?_⟩
    intro i
    rcases lt_or_ge (x i) 0 with hi | hi
    · cases h : givenSplit i <;> simp [term, hi, h, abs_of_neg hi, ho.neg_pow]
    · simp [term, hi.not_gt, abs_of_nonneg hi]
  · rintro ⟨side,x,hp,hx⟩
    refine ⟨fun i => if givenSplit i = side i then x i else -x i, retag hx ?_ ?_⟩
    · intro i
      split <;> simp [(hp i).ne']
    · intro i
      cases h₁ : givenSplit i <;> cases h₂ : side i <;> simp [term, h₁, h₂, ho.neg_pow]

private theorem sign_bound {k n : ℕ} (hn : 2 ≤ n) (hk : 2*n ≤ k)
    (h : signed k n) : ¬ lps k := by
  intro H
  have : Nonempty (Slots n) := ⟨Sum.inl ⟨0,by omega⟩⟩
  have hpos : ∃ side : Slots n → Bool, positive k side := by
    rcases Nat.even_or_odd k with h₀ | h₀
    · exact ⟨_, (even_signs h₀).mp h⟩
    · exact (odd_signs h₀).mp h
  obtain ⟨s,hs⟩ := hpos
  have ht := H _ s hs
  simp only [Slots, Fintype.card_sum, Fintype.card_fin] at ht
  omega

/- Pick one integer from each of q disjoint intervals of length M.
   The i-th power sum has O(M^i) possible values. -/
private def entry {q M : ℕ} (f : Fin q → Fin M) (j : Fin q) : ℕ :=
  (f j).val + M*j.val

private theorem entry_div {q M : ℕ} (f : Fin q → Fin M) (j : Fin q) :
    entry f j / M = j.val := by
  unfold entry
  rw [Nat.add_mul_div_left _ _ (by have := (f j).isLt; omega),
    Nat.div_eq_of_lt (f j).isLt, zero_add]

private theorem entry_inj {q M : ℕ} (f : Fin q → Fin M) :
    Function.Injective (fun j => (entry f j : ℤ)) := by
  intro i j h
  change (entry f i : ℤ) = (entry f j : ℤ) at h
  have e : entry f i = entry f j := by exact_mod_cast h
  apply Fin.ext
  rw [← entry_div f i, ← entry_div f j, e]

private def samples {q M : ℕ} (f : Fin q → Fin M) : Finset ℤ :=
  univ.image fun j => (entry f j : ℤ)

private theorem samples_inj {q M : ℕ} : Function.Injective (@samples q M) := by
  intro f g h
  funext j
  have hm : (entry f j : ℤ) ∈ samples g := by
    rw [← h]
    exact mem_image_of_mem _ (mem_univ j)
  obtain ⟨i,_,hi⟩ := mem_image.mp hm
  have e : entry g i = entry f j := by exact_mod_cast hi
  have hij : i = j := Fin.ext (by rw [← entry_div g i, ← entry_div f j, e])
  subst i
  unfold entry at e
  exact Fin.ext (by omega)

private def coeff (q j : ℕ) := q*q^(j+1)

private theorem sum_bound {q M : ℕ} (hq : 0 < q) (f : Fin q → Fin M) (j : ℕ) :
    ∑ i, (entry f i)^(j+1) < coeff q j * M^(j+1) := by
  calc
    _ < ∑ _i : Fin q, (q*M)^(j+1) := by
      refine sum_lt_sum_of_nonempty ⟨⟨0,hq⟩,mem_univ _⟩ ?_
      intro i _
      apply Nat.pow_lt_pow_left _ (by omega)
      have h := Nat.mul_le_mul_left M i.isLt
      rw [Nat.mul_succ, mul_comm M q] at h
      unfold entry
      have := (f i).isLt
      omega
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, coeff, mul_pow, mul_assoc]

private theorem exponent_sum (k : ℕ) :
    (∑ i : Fin k, (i.val+1)) = k*(k+1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1), sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_id, mul_one]
  have h := sum_range_id_mul_two k
  have g : k * (k-1) + 2*k = k*(k+1) := by
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one]; ring
  omega

private theorem collide (k : ℕ) :
    ∃ A B : Finset ℤ, A ≠ B ∧ A.card = k*(k+1)/2+1 ∧ B.card = k*(k+1)/2+1 ∧
      ∀ j : ℕ, j ≤ k → ∑ x ∈ A, x^j = ∑ x ∈ B, x^j := by
  let q := k*(k+1)/2+1
  have hq : 0 < q := Nat.succ_pos _
  let C := ∏ j : Fin k, coeff q j.val
  let M := C+1
  let F : (Fin q → Fin M) → ((j : Fin k) → Fin (coeff q j.val * M^(j.val+1))) :=
    fun f j => ⟨_, sum_bound hq f j.val⟩
  have hcard : Fintype.card ((j : Fin k) → Fin (coeff q j.val * M^(j.val+1))) <
      Fintype.card (Fin q → Fin M) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_pi]
    simp only [Fintype.card_fin, prod_mul_distrib, prod_pow_eq_pow_sum, exponent_sum]
    change C * M ^ (k*(k+1)/2) < M ^ (k*(k+1)/2+1)
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) (pow_pos (Nat.succ_pos C) _)
  obtain ⟨f,g,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
  have hlen (s : Fin q → Fin M) : (samples s).card = q := by
    rw [samples, card_image_of_injective _ (entry_inj s), card_univ, Fintype.card_fin]
  refine ⟨samples f, samples g, fun e => hne (samples_inj e), hlen f, hlen g, ?_⟩
  intro j hj
  cases j with
  | zero => simp [hlen]
  | succ j =>
    have h : ∑ i, (entry f i)^(j+1) = ∑ i, (entry g i)^(j+1) :=
      congrArg Fin.val (congrFun he ⟨j,hj⟩)
    unfold samples
    rw [sum_image (entry_inj f).injOn, sum_image (entry_inj g).injOn]
    exact_mod_cast h

private def moments (k : ℕ) (A B : Finset ℤ) : Prop :=
  ∀ j : ℕ, j ≤ k → ∑ x ∈ A, x^j = ∑ x ∈ B, x^j

private def pair (k m : ℕ) : Prop :=
  ∃ A B : Finset ℤ, A.card = m ∧ B.card = m ∧ Disjoint A B ∧ moments k A B

private theorem seed {k : ℕ} (hk : 2 ≤ k) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ k*(k+1)/2+1 ∧ pair k m := by
  obtain ⟨A,B,hne,ha,hb,he⟩ := collide k
  have h₁ := card_sdiff_add_card_inter A B
  have h₂ := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h₂
  have hm : 0 < (A \ B).card :=
    card_pos.mpr (sdiff_nonempty.mpr fun h => hne (eq_of_subset_of_card_le h (by omega)))
  have hm' : (B \ A).card = (A \ B).card := by omega
  have hd : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hsum : moments k (A \ B) (B \ A) := by
    intro j hj
    rw [← sdiff_inter_self_left A B, ← sdiff_inter_self_right B A,
      sum_sdiff_eq_sub inter_subset_left, sum_sdiff_eq_sub inter_subset_right, he j hj]
  refine ⟨(A \ B).card, ?_, by omega, A \ B, B \ A, rfl, hm', hd, hsum⟩
  by_contra! hn
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (A \ B).card = 1 by omega)
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (B \ A).card = 1 by omega)
  have hxy := hsum 1 (by omega)
  simp [hx,hy] at hxy
  exact disjoint_left.mp hd (show x ∈ A \ B by simp [hx]) (by simp [hy,hxy])

private def shift (A : Finset ℤ) (t : ℤ) := A.image fun x => x + t

private theorem shift_inj (t : ℤ) : Function.Injective (fun x : ℤ => x + t) :=
  fun _ _ h => add_right_cancel h

private theorem shift_card (A : Finset ℤ) (t : ℤ) : (shift A t).card = A.card :=
  card_image_of_injective _ (shift_inj t)

private theorem shift_disjoint {A B : Finset ℤ} (h : Disjoint A B) (t : ℤ) :
    Disjoint (shift A t) (shift B t) := by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,e⟩ := mem_image.mp hw
  exact disjoint_left.mp h hx (shift_inj t e ▸ hy)

private theorem shift_moments {k : ℕ} {A B : Finset ℤ} (h : moments k A B) (t : ℤ) :
    moments k (shift A t) (shift B t) := by
  intro j hj
  unfold shift
  rw [sum_image (shift_inj t).injOn, sum_image (shift_inj t).injOn]
  simp_rw [add_pow]
  rw [sum_comm, sum_comm (s := B)]
  apply sum_congr rfl
  intro i hi
  rw [← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul, h i (by have := mem_range.mp hi; omega)]

/-- Either extremum of the union can be put on the first side. -/
private theorem endpoints {k m : ℕ} (hp : pair k m) (hm : 0 < m) :
    (∃ A B : Finset ℤ, A.card = m ∧ B.card = m ∧ Disjoint A B ∧ moments k A B ∧
        ∃ z ∈ A, ∀ x ∈ A ∪ B, z ≤ x) ∧
    (∃ A B : Finset ℤ, A.card = m ∧ B.card = m ∧ Disjoint A B ∧ moments k A B ∧
        ∃ z ∈ A, ∀ x ∈ A ∪ B, x ≤ z) := by
  obtain ⟨A,B,ha,hb,hd,he⟩ := hp
  have hne : (A ∪ B).Nonempty :=
    (card_pos.mp (show 0 < A.card by omega)).mono subset_union_left
  have he' : moments k B A := fun j hj => (he j hj).symm
  constructor
  · rcases mem_union.mp (min'_mem _ hne) with h | h
    · exact ⟨A,B,ha,hb,hd,he,_,h,fun _ hx => min'_le _ _ hx⟩
    · exact ⟨B,A,hb,ha,hd.symm,he',_,h,fun x hx =>
        min'_le (A ∪ B) x (by rwa [union_comm])⟩
  · rcases mem_union.mp (max'_mem _ hne) with h | h
    · exact ⟨A,B,ha,hb,hd,he,_,h,fun _ hx => le_max' _ _ hx⟩
    · exact ⟨B,A,hb,ha,hd.symm,he',_,h,fun x hx =>
        le_max' (A ∪ B) x (by rwa [union_comm])⟩

private theorem start_at {k m : ℕ} (hp : pair k m) (hm : 0 < m) (z : ℤ) :
    ∃ A B : Finset ℤ, A.card = m ∧ B.card = m ∧ Disjoint A B ∧ moments k A B ∧
        z ∈ A ∧ (∀ x ∈ A, z ≤ x) ∧ (∀ x ∈ B, z < x) := by
  obtain ⟨A,B,ha,hb,hd,he,t,ht,hmin⟩ := (endpoints hp hm).1
  refine ⟨shift A (z-t), shift B (z-t), (shift_card _ _).trans ha, (shift_card _ _).trans hb,
    shift_disjoint hd _, shift_moments he _, mem_image.mpr ⟨t,ht,by omega⟩,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    have := hmin a (mem_union_left _ ha')
    omega
  · intro x hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
    have := hmin b (mem_union_right _ hb')
    have hbt : b ≠ t := fun h => disjoint_left.mp hd ht (h ▸ hb')
    omega

private theorem separated {A B : Finset ℤ} {z : ℤ}
    (h : ∀ x ∈ A, x ≤ z) (g : ∀ x ∈ B, z < x) : Disjoint A B :=
  disjoint_left.mpr fun x hx hy => (g x hy).not_ge (h x hx)

/-- Splice two pairs either with a gap or by cancelling a single shared endpoint.
The latter possibility is what produces consecutive increments in the sizes. -/
private theorem splice {k t m : ℕ} (ht : 0 < t) (hm : 0 < m) (h : pair k t) (p : pair k m) :
    pair k (t + m) ∧ pair k (t + (m-1)) := by
  obtain ⟨A,B,ha,hb,hd,he,z,hz,hmax⟩ := (endpoints h ht).2
  have hi : ∀ x ∈ A, x ≤ z := fun x hx => hmax x (mem_union_left _ hx)
  have hj : ∀ x ∈ B, x ≤ z := fun x hx => hmax x (mem_union_right _ hx)
  constructor
  · obtain ⟨P,Q,hp,hq,hpq,hpow,_,hl,hr⟩ := start_at p hm (z+1)
    have hl' : ∀ x ∈ P, z < x := fun x hx => by have := hl x hx; omega
    have hr' : ∀ x ∈ Q, z < x := fun x hx => by have := hr x hx; omega
    have h₁ := separated hi hl'
    have h₂ := separated hj hr'
    refine ⟨A ∪ P, B ∪ Q, ?_, ?_, ?_, ?_⟩
    · rw [card_union_of_disjoint h₁, ha, hp]
    · rw [card_union_of_disjoint h₂, hb, hq]
    · exact disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨hd,separated hi hr'⟩,
         disjoint_union_right.mpr ⟨(separated hj hl').symm,hpq⟩⟩
    · intro j hkj
      rw [sum_union h₁, sum_union h₂, he j hkj, hpow j hkj]
  · obtain ⟨P,Q,hp,hq,hpq,hpow,hz',hl,hr⟩ := start_at p hm z
    have hi' : ∀ x ∈ A.erase z, x ≤ z := fun x hx => hi x (mem_of_mem_erase hx)
    have hl' : ∀ x ∈ P.erase z, z < x := fun x hx =>
      lt_of_le_of_ne (hl x (mem_of_mem_erase hx)) (ne_of_mem_erase hx).symm
    have h₁ := separated hi' hr
    have h₂ := separated hj hl'
    refine ⟨A.erase z ∪ Q, B ∪ P.erase z, ?_, ?_, ?_, ?_⟩
    · rw [card_union_of_disjoint h₁, card_erase_of_mem hz, ha, hq]
      omega
    · rw [card_union_of_disjoint h₂, card_erase_of_mem hz', hb, hp]
    · exact disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨hd.mono_left (erase_subset _ _), separated hi' hl'⟩,
         disjoint_union_right.mpr ⟨(separated hj hr).symm, hpq.symm.mono_right (erase_subset _ _)⟩⟩
    · intro j hkj
      rw [sum_union h₁, sum_union h₂, sum_erase_eq_sub hz, sum_erase_eq_sub hz',
        he j hkj, hpow j hkj]
      ring

private theorem repeat_add {k m : ℕ} (hm : 2 ≤ m) (p : pair k m) (a b : ℕ) :
    pair k (m + a*m + b*(m-1)) := by
  have hbase : pair k (m + a*m) := by
    induction a with
    | zero => simpa
    | succ a ih =>
      rw [Nat.succ_mul, ← add_assoc]
      exact (splice (by omega) (by omega) ih p).1
  induction b with
  | zero => simpa
  | succ b ih =>
    rw [Nat.succ_mul, ← add_assoc]
    exact (splice (by omega) (by omega) ih p).2

private theorem large_pair {k n : ℕ} (hk : 2 ≤ k) (hn : (k*(k+1)/2)^2 < n) :
    pair k n := by
  obtain ⟨m,hm,hq,p⟩ := seed hk
  have hq' : m-1 ≤ k*(k+1)/2 := by omega
  have h₀ : (m-1)^2 < n := lt_of_le_of_lt (Nat.pow_le_pow_left hq' 2) hn
  have he : (m-1)^2+1 = m + (m-2)*(m-1) := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hm
    simp only [show 2+c-1 = c+1 by omega, show 2+c-2 = c by omega]
    ring
  have hd : 0 < m-1 := by omega
  let a := (n-m) % (m-1)
  let b := (n-m) / (m-1)
  have ha : a < m-1 := Nat.mod_lt _ hd
  have hb : m-2 ≤ b := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hrep : n = m + a*m + (b-a)*(m-1) := by
    have ht : a + (m-1)*b = n-m := Nat.mod_add_div _ _
    have hmul : a*m = a*(m-1)+a := by
      rw [← Nat.mul_succ, show (m-1).succ = m by omega]
    rw [Nat.sub_mul, hmul, mul_comm b]
    have he' := Nat.mul_le_mul_right (m-1) (show a ≤ b by omega)
    rw [mul_comm b] at he'
    omega
  rw [hrep]
  exact repeat_add hm p a (b-a)

private theorem enum_sum {s : Finset ℤ} {n : ℕ} (e : Fin n ≃ s) (j : ℕ) :
    ∑ i, (e i).val^j = ∑ x ∈ s, x^j := by
  rw [← sum_finset_coe (fun x => x^j) s]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private theorem no_opposites {n j : ℕ} {x : Slots n → ℤ}
    (hinj : Function.Injective x) (hp : ∀ i, 0 < x i) (hj : 1 ≤ j) (u v : Slots n) :
    term j givenSplit x u + term j givenSplit x v ≠ 0 := by
  have hu := pow_pos (hp u) j
  have hv := pow_pos (hp v) j
  by_cases he : u = v
  · subst v
    unfold term
    split <;> omega
  have hne : x u ^ j ≠ x v ^ j := fun heq =>
    he (hinj ((pow_left_inj₀ (hp u).le (hp v).le (by omega : j ≠ 0)).mp heq))
  unfold term
  split <;> split <;> omega

private theorem to_slots {k n : ℕ} (hn : 0 < n) (h : pair k n) :
    ∃ x : Slots n → ℤ, Function.Injective x ∧ (∀ i, 0 < x i) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k → equation j givenSplit x := by
  obtain ⟨A,B,ha,hb,hd,he,hz,hle,hlt⟩ := start_at h hn 0
  let X : Fin n ≃ B := (equivFinOfCardEq hb).symm
  let Y : Fin (n-1) ≃ A.erase 0 :=
    (equivFinOfCardEq ((card_erase_of_mem hz).trans (congrArg (· - 1) ha))).symm
  let x : Slots n → ℤ := Sum.elim (fun i => (X i).val) (fun i => (Y i).val)
  have hxy (i : Fin n) (j : Fin (n-1)) : (X i).val ≠ (Y j).val := by
    intro e
    exact disjoint_left.mp hd (mem_of_mem_erase (Y j).property) (e ▸ (X i).property)
  have hinj : Function.Injective x := by
    rintro (i|i) (j|j) hij
    · exact congrArg Sum.inl (X.injective (Subtype.ext hij))
    · exact (hxy i j hij).elim
    · exact (hxy j i hij.symm).elim
    · exact congrArg Sum.inr (Y.injective (Subtype.ext hij))
  have hp : ∀ i, 0 < x i := by
    rintro (i|i)
    · exact hlt _ (X i).property
    · exact lt_of_le_of_ne (hle _ (mem_of_mem_erase (Y i).property))
        (ne_of_mem_erase (Y i).property).symm
  refine ⟨x,hinj,hp,fun j hj hjk =>
    ⟨fun i => (hp i).ne',?_,no_opposites hinj hp hj⟩⟩
  rw [Fintype.sum_sum_type]
  change (∑ i, (X i).val^j) + (∑ i, -((Y i).val^j)) = 0
  rw [sum_neg_distrib, enum_sum X, enum_sum Y, sum_erase_eq_sub hz, he j hjk,
    zero_pow (by omega : j ≠ 0), sub_zero, add_neg_cancel]
end
end OMA.S_mo_510933
open OMA.S_mo_510933
theorem OMA.solution : type_of% @OMA.S_mo_510933.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k n _ hn
    exact ⟨fun he => even_signs he, fun ho => odd_signs ho, sign_bound hn⟩
  · intro k hk
    obtain ⟨n,hn,hq,h⟩ := seed hk
    exact ⟨n,hn,hq,to_slots (by omega) h⟩
  · intro k n hk hn
    exact to_slots (by omega) (large_pair hk hn)
