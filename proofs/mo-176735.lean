import OMAStatements.S_mo_176735

/-!
We peel signed layers in order of increasing absolute value. The resulting
inequality applies to the signed squares of any test function. A two-square
identity for each edge then gives the sharp upper bound.
-/

open OMA.S_mo_176735

namespace MO176735

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem mass_nonneg (x : V → ℝ) : 0 ≤ mass G x :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem energy_bound (x : V → ℝ) : energy G x ≤ 2 * mass G x := by
  unfold energy mass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (x p.1 + x p.2)]

private theorem rayleigh_bdd :
    BddAbove (Set.range fun x : V → ℝ => energy G x / mass G x) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨x, rfl⟩
  change energy G x / mass G x ≤ 2
  rcases (mass_nonneg G x).eq_or_lt with h | h
  · rw [← h, div_zero]
    norm_num
  · exact (div_le_iff₀ h).mpr (energy_bound G x)

private theorem cut_energy {z : V → ℝ} (hz : IsCut z) :
    2 * crossing G z ≤ energy G z := by
  unfold crossing energy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rcases hz p.1 with h | h | h <;> rcases hz p.2 with k | k | k <;> norm_num [h, k]

private theorem crossing_le {z : V → ℝ} (hz : IsCut z) : crossing G z ≤ mass G z := by
  linarith [cut_energy G hz, energy_bound G z]

private theorem score_le_one {z : V → ℝ} (hz : IsCut z) :
    crossing G z / mass G z ≤ 1 := by
  rcases (mass_nonneg G z).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  · exact (div_le_iff₀ h).mpr (by simpa using crossing_le G hz)

private theorem cut_bdd :
    BddAbove {r | ∃ z : V → ℝ, IsCut z ∧ crossing G z / mass G z = r} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact score_le_one G hz

private theorem cut_le {z : V → ℝ} (hz : IsCut z) :
    crossing G z / mass G z ≤ dualCheeger G :=
  le_csSup (cut_bdd G) ⟨z, hz, rfl⟩

private theorem deficit_nonneg : 0 ≤ 1 - dualCheeger G := by
  apply sub_nonneg.mpr
  refine csSup_le ⟨_, fun _ => 0, fun _ => Or.inl rfl, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact score_le_one G hz

private theorem full_le_dual : maxCut G ≤ dualCheeger G := by
  refine csSup_le ⟨_, fun _ => 1, fun _ => Or.inl rfl, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact cut_le G (z := z) fun i => Or.inr (hz i)

private theorem cut_lower : 2 * dualCheeger G ≤ lambdaMax G := by
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine csSup_le ⟨_, fun _ => 0, fun _ => Or.inl rfl, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, ← mul_div_assoc]
  exact le_trans (div_le_div_of_nonneg_right (cut_energy G hz) (mass_nonneg G z))
    (le_csSup (rayleigh_bdd G) ⟨z, rfl⟩)

private noncomputable def weight (x : V → ℝ) : ℝ :=
  ∑ p ∈ arcs G, (|x p.1| + |x p.2|)

private noncomputable def loss (x : V → ℝ) : ℝ :=
  ∑ p ∈ arcs G, |x p.1 + x p.2|

private theorem cut_sweep {z : V → ℝ} (hz : IsCut z) :
    (1 - dualCheeger G) * weight G z ≤ loss G z := by
  have hw : weight G z = mass G z := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases hz p.1 with h | h | h <;> rcases hz p.2 with k | k | k <;> norm_num [h, k]
  have hl : loss G z = weight G z - crossing G z := by
    unfold loss weight crossing
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases hz p.1 with h | h | h <;> rcases hz p.2 with k | k | k <;> norm_num [h, k]
  rw [hl, hw]
  rcases (mass_nonneg G z).eq_or_lt with h | h
  · have hc := crossing_le G hz
    rw [← h, mul_zero]
    linarith
  · linarith [(div_le_iff₀ h).mp (cut_le G hz)]

private noncomputable def tag (a : ℝ) : ℝ :=
  if 0 < a then 1 else if a < 0 then -1 else 0

private theorem tag_cut (a : ℝ) : tag a = 0 ∨ tag a = 1 ∨ tag a = -1 := by
  unfold tag
  split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

private theorem peel_single (a m : ℝ) (h : a ≠ 0 → m ≤ |a|) :
    |a| = |a - m * tag a| + m * |tag a| := by
  rcases lt_trichotomy 0 a with ha | ha | ha
  · have hh := h ha.ne'
    rw [abs_of_pos ha] at hh
    simp [tag, ha, abs_of_pos ha, abs_of_nonneg (sub_nonneg.mpr hh)]
  · simp [← ha, tag]
  · have hh := h ha.ne
    rw [abs_of_neg ha] at hh
    have ht : tag a = -1 := by simp [tag, ha, ha.not_gt]
    rw [ht, abs_of_neg ha, abs_of_nonpos (show a - m * -1 ≤ 0 by linarith)]
    norm_num

private theorem peel_pair (a c m : ℝ) (ha : a ≠ 0 → m ≤ |a|) (hc : c ≠ 0 → m ≤ |c|) :
    |a + c| = |(a - m * tag a) + (c - m * tag c)| + m * |tag a + tag c| := by
  rcases lt_trichotomy 0 a with h | h | h
  · have ha' := ha h.ne'
    rw [abs_of_pos h] at ha'
    have ta : tag a = 1 := by simp [tag, h]
    rcases lt_trichotomy 0 c with k | k | k
    · have hc' := hc k.ne'
      rw [abs_of_pos k] at hc'
      have tc : tag c = 1 := by simp [tag, k]
      rw [ta, tc, abs_of_nonneg (by linarith : 0 ≤ a + c),
        abs_of_nonneg (by linarith : 0 ≤ (a - m * 1) + (c - m * 1))]
      norm_num
      ring
    · subst c
      simpa [tag] using peel_single a m ha
    · have tc : tag c = -1 := by simp [tag, k, k.not_gt]
      rw [ta, tc, show (a - m * 1) + (c - m * -1) = a + c by ring]
      simp
  · subst a
    simpa [tag] using peel_single c m hc
  · have ha' := ha h.ne
    rw [abs_of_neg h] at ha'
    have ta : tag a = -1 := by simp [tag, h, h.not_gt]
    rcases lt_trichotomy 0 c with k | k | k
    · have tc : tag c = 1 := by simp [tag, k]
      rw [ta, tc, show (a - m * -1) + (c - m * 1) = a + c by ring]
      simp
    · subst c
      simpa [tag] using peel_single a m ha
    · have hc' := hc k.ne
      rw [abs_of_neg k] at hc'
      have tc : tag c = -1 := by simp [tag, k, k.not_gt]
      rw [ta, tc, abs_of_nonpos (by linarith : a + c ≤ 0),
        abs_of_nonpos (by linarith : (a - m * -1) + (c - m * -1) ≤ 0)]
      norm_num
      ring

/-- Remove the smallest positive level of |x|. Both edge sums split exactly,
including on edges with opposite signs. -/
private theorem sweep_aux (s : Finset V) (x : V → ℝ) (hs : ∀ i, i ∈ s ↔ x i ≠ 0) :
    (1 - dualCheeger G) * weight G x ≤ loss G x := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun j => |x j|) hn
      let m := |x i|
      let z : V → ℝ := fun j => tag (x j)
      let y : V → ℝ := fun j => x j - m * z j
      have hm : 0 ≤ m := abs_nonneg _
      have hm' : ∀ j, x j ≠ 0 → m ≤ |x j| := fun j hj => hmin j ((hs j).mpr hj)
      have hzi : y i = 0 := by
        rcases lt_or_gt_of_ne ((hs i).mp hi) with h | h
        · simp [y, m, z, tag, h, h.not_gt, abs_of_neg h]
        · simp [y, m, z, tag, h, abs_of_pos h]
      let t := Finset.univ.filter fun j => y j ≠ 0
      have ht (j : V) : j ∈ t ↔ y j ≠ 0 := by simp [t]
      have hsub : t ⊆ s := by
        intro j hj
        apply (hs j).mpr
        intro he
        apply (ht j).mp hj
        simp [y, he, z, tag]
      have hproper : t ⊂ s := (Finset.ssubset_iff_of_subset hsub).mpr
        ⟨i, hi, fun h => (ht i).mp h hzi⟩
      have hw : weight G x = weight G y + m * weight G z := by
        unfold weight
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        have a : |x p.1| = |y p.1| + m * |z p.1| := peel_single _ _ (hm' p.1)
        have c : |x p.2| = |y p.2| + m * |z p.2| := peel_single _ _ (hm' p.2)
        rw [a, c]
        ring
      have hl : loss G x = loss G y + m * loss G z := by
        unfold loss
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => peel_pair _ _ m (hm' p.1) (hm' p.2)
      have hz : IsCut z := fun j => tag_cut (x j)
      rw [hw, hl, mul_add, mul_left_comm (1 - dualCheeger G) m]
      exact add_le_add (ih t hproper y ht) (mul_le_mul_of_nonneg_left (cut_sweep G hz) hm)
    · have hx : ∀ i, x i = 0 := fun i => by
        by_contra h
        exact hn ⟨i, (hs i).mpr h⟩
      simp [weight, loss, hx]

private theorem signed_sweep (x : V → ℝ) :
    (1 - dualCheeger G) * weight G x ≤ loss G x := by
  apply sweep_aux G (Finset.univ.filter fun i => x i ≠ 0)
  intro i
  simp

/-- Supporting-line estimate for the signed square on one edge. -/
private theorem edge_bound (a c b v : ℝ) (hb : 0 ≤ b) (hv : 0 ≤ v) :
    2 * b * |(a * |a| + c * |c|)| + 2 * v * ((a - c) ^ 2 - (a ^ 2 + c ^ 2)) ≤
      (1 + b ^ 2 + v ^ 2) * (a ^ 2 + c ^ 2) := by
  by_cases h : 0 ≤ a * c
  · have ha : |(a * |a| + c * |c|)| ≤ a ^ 2 + c ^ 2 := by
      simpa only [abs_mul, abs_abs, ← sq, sq_abs] using abs_add_le (a * |a|) (c * |c|)
    have hd : 0 ≤ a ^ 2 + c ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hu : 2 * b ≤ 1 + b ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (1 - b), sq_nonneg v]
    have hm := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2 * b)
    nlinarith only [hm, mul_le_mul_of_nonneg_right hu hd, mul_nonneg hv h]
  · have hdiff : |(a * |a| + c * |c|)| = |a ^ 2 - c ^ 2| := by
      rcases mul_neg_iff.mp (lt_of_not_ge h) with ⟨ha, hc⟩ | ⟨ha, hc⟩
      · rw [abs_of_pos ha, abs_of_neg hc]
        congr 1
        ring
      · rw [abs_of_neg ha, abs_of_pos hc, ← abs_neg (a ^ 2 - c ^ 2)]
        congr 1
        ring
    rw [hdiff]
    rcases le_total 0 (a ^ 2 - c ^ 2) with hm | hm
    · rw [abs_of_nonneg hm]
      nlinarith only [sq_nonneg ((1 - b) * a + v * c), sq_nonneg (v * a + (1 + b) * c)]
    · rw [abs_of_nonpos hm]
      nlinarith only [sq_nonneg ((1 - b) * c + v * a), sq_nonneg (v * c + (1 + b) * a)]

/-- Apply the cut estimate to the signed squares and sum the edge bounds. -/
private theorem summed_bound (x : V → ℝ) (v : ℝ) (hv : 0 ≤ v) :
    2 * (1 - dualCheeger G) ^ 2 * mass G x + 2 * v * (energy G x - mass G x) ≤
      (1 + (1 - dualCheeger G) ^ 2 + v ^ 2) * mass G x := by
  let b := 1 - dualCheeger G
  let y : V → ℝ := fun i => x i * |x i|
  have hw : weight G y = mass G x := by
    simp only [weight, y, mass, abs_mul, abs_abs, ← sq, sq_abs]
  have ht : b * mass G x ≤ loss G y := by
    rw [← hw]
    exact signed_sweep G y
  have hb : 0 ≤ b := deficit_nonneg G
  calc
    _ = 2 * b * (b * mass G x) + 2 * v * (energy G x - mass G x) := by unfold b; ring
    _ ≤ 2 * b * loss G y + 2 * v * (energy G x - mass G x) :=
      add_le_add_left (mul_le_mul_of_nonneg_left ht (by positivity)) _
    _ ≤ (1 + b ^ 2 + v ^ 2) * mass G x := by
      unfold loss energy mass
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p _ => edge_bound (x p.1) (x p.2) b v hb hv

private theorem rayleigh_upper (x : V → ℝ) :
    energy G x / mass G x ≤ 1 + Real.sqrt (1 - (1 - dualCheeger G) ^ 2) := by
  let v := energy G x / mass G x - 1
  have hl : 0 ≤ Real.sqrt (1 - (1 - dualCheeger G) ^ 2) := Real.sqrt_nonneg _
  rcases le_or_gt v 0 with hv | hv
  · unfold v at hv
    linarith
  have hm : 0 < mass G x := by
    rcases (mass_nonneg G x).eq_or_lt with h | h
    · unfold v at hv
      rw [← h, div_zero] at hv
      linarith
    · exact h
  have he : energy G x - mass G x = v * mass G x := by
    unfold v
    rw [sub_mul, div_mul_cancel₀ _ hm.ne', one_mul]
  have hb := summed_bound G x v hv.le
  rw [he] at hb
  have hs : v ^ 2 ≤ 1 - (1 - dualCheeger G) ^ 2 := by
    apply le_of_mul_le_mul_right _ hm
    nlinarith only [hb]
  have h := Real.le_sqrt_of_sq_le hs
  unfold v at h
  linarith

/-- The lower inequalities come from nested test families. The upper one
holds for every real test function. -/
theorem bounds :
    maxCut G ≤ dualCheeger G ∧
    2 * dualCheeger G ≤ lambdaMax G ∧
    lambdaMax G ≤ 1 + Real.sqrt (1 - (1 - dualCheeger G) ^ 2) := by
  refine ⟨full_le_dual G, cut_lower G, csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨x, rfl⟩
  exact rayleigh_upper G x

end MO176735

theorem OMA.solution : type_of% @OMA.S_mo_176735.main := by
  intro V _ G
  exact MO176735.bounds G
