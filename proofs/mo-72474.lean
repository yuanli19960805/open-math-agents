import OMAStatements.S_mo_72474

open OMA.S_mo_72474
open Complex Filter Topology Set
open scoped ComplexConjugate

namespace MO72474

variable {a : ℕ → ℝ}

/-- The linear terms cancel in the primary Weierstrass factor. -/
private theorem primary {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖(1 - u) * Complex.exp u - 1‖ ≤ Real.exp 1 * ‖u‖ ^ 2 := by
  have hc : Complex.exp u * Complex.exp (-u) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hid : (1 - u) * Complex.exp u - 1 =
      -(Complex.exp u * (Complex.exp (-u) - 1 - -u)) := by
    rw [mul_sub, mul_sub, hc]
    ring
  rw [hid, norm_neg, norm_mul]
  have h := Complex.norm_exp_sub_one_sub_id_le (x := -u) (by simpa using hu)
  rw [norm_neg] at h
  exact mul_le_mul ((norm_exp_le_exp_norm u).trans (Real.exp_le_exp.mpr hu)) h
    (norm_nonneg _) (Real.exp_pos _).le

private theorem majorant (hs : Summable (fun n => a n ^ 2)) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖factor a n z - 1‖ ≤ (Real.exp 1 * R ^ 2) * a n ^ 2 := by
  have hz : Tendsto (fun n => a n ^ 2 * R ^ 2) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.mul_const (R ^ 2)
  filter_upwards [hz.eventually_le_const zero_lt_one] with n hn z hR
  have hbound : ‖(a n : ℂ) * z‖ ^ 2 ≤ a n ^ 2 * R ^ 2 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR _) (sq_nonneg _)
  have hsmall : ‖(a n : ℂ) * z‖ ≤ 1 := by nlinarith only [hbound.trans hn]
  refine (primary hsmall).trans ?_
  rw [mul_assoc, mul_comm (R ^ 2)]
  exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le

private theorem factor_diff (a : ℕ → ℝ) (n : ℕ) : Differentiable ℂ (factor a n) := by
  unfold factor
  fun_prop

private theorem converge (hs : Summable (fun n => a n ^ 2)) :
    HasProdLocallyUniformlyOn (factor a) (product a) univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (α := ℂ))
  have hmaj : ∀ᶠ n in atTop, ∀ z ∈ K,
      ‖factor a n z - 1‖ ≤ Real.exp 1 * R ^ 2 * a n ^ 2 := by
    filter_upwards [majorant hs R] with n hn z hz using hn z (hR z hz)
  have h := Summable.hasProdUniformlyOn_nat_one_add (f := fun n z => factor a n z - 1)
    hK (hs.mul_left (Real.exp 1 * R ^ 2)) hmaj
    (fun n => ((factor_diff a n).continuous.sub continuous_const).continuousOn)
  simpa only [add_sub_cancel] using! h

private theorem entire (hs : Summable (fun n => a n ^ 2)) (m : ℕ) :
    Differentiable ℂ (completed m a) := by
  have hp : Differentiable ℂ (product a) := by
    rw [← differentiableOn_univ]
    apply (converge hs).tendstoLocallyUniformlyOn_finsetRange.differentiableOn _ isOpen_univ
    exact Eventually.of_forall fun _ =>
      (Differentiable.fun_finsetProd (fun n _ => factor_diff a n)).differentiableOn
  have hw : Differentiable ℂ spectral := by unfold spectral; fun_prop
  exact (hw.pow _).mul (hp.comp hw)

private theorem symmetries (hs : Summable (fun n => a n ^ 2)) (m : ℕ) (s : ℂ) :
    completed m a (1 - s) = completed m a s ∧
      completed m a (conj s) = conj (completed m a s) := by
  have hc (z : ℂ) : product a (conj z) = conj (product a z) := by
    have h := ((converge hs).hasProd (mem_univ z)).map (starRingEnd ℂ) continuous_conj
    simpa only [Function.comp_def, factor, map_mul, map_sub, map_one, conj_ofReal,
      ← exp_conj, product] using h.tprod_eq
  have hw : spectral (1 - s) = spectral s := by unfold spectral; ring
  have hw' : spectral (conj s) = conj (spectral s) := by simp [spectral]
  unfold completed
  rw [hw, hw', hc, map_mul, map_pow]
  exact ⟨rfl, rfl⟩

private theorem zerosP (hs : Summable (fun n => a n ^ 2)) (z : ℂ) :
    product a z = 0 ↔ ∃ n, (a n : ℂ) * z = 1 := by
  have hz (n : ℕ) : factor a n z = 0 ↔ (a n : ℂ) * z = 1 := by
    rw [factor, mul_eq_zero, sub_eq_zero, or_iff_left (Complex.exp_ne_zero _), eq_comm]
  constructor
  · intro he
    by_contra! hn
    have hsum : Summable (fun n => ‖factor a n z - 1‖) := by
      apply (hs.mul_left (Real.exp 1 * ‖z‖ ^ 2)).of_norm_bounded_eventually
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [majorant hs ‖z‖] with n h
      simpa using h z le_rfl
    have hne : ∀ n, 1 + (factor a n z - 1) ≠ 0 := by
      intro n
      rw [add_sub_cancel, ne_eq, hz]
      exact hn n
    have h := tprod_one_add_ne_zero_of_summable (f := fun n => factor a n z - 1) hne hsum
    simp only [add_sub_cancel] at h
    exact h he
  · rintro ⟨n, hn⟩
    exact (hasProd_zero_of_exists_eq_zero (f := fun i => factor a i z)
      ⟨n, (hz n).mpr hn⟩).tprod_eq

private theorem zeros (hs : Summable (fun n => a n ^ 2)) (m : ℕ) (s : ℂ) :
    completed m a s = 0 ↔
      (0 < m ∧ (s = 0 ∨ s = 1)) ∨ ∃ n, (a n : ℂ) * spectral s = 1 := by
  rw [completed, mul_eq_zero, zerosP hs]
  by_cases hm : m = 0
  · simp [hm]
  rw [pow_eq_zero_iff hm, spectral, mul_eq_zero, sub_eq_zero]
  simp [Nat.pos_of_ne_zero hm, eq_comm]

private theorem realRelation {s : ℂ} {r : ℝ} (hr : 0 < r) (hi : s.im = 0)
    (h : (r : ℂ) * spectral s = 1) :
    r * (s.re * (1 - s.re)) = 1 ∧ 0 < s.re ∧ s.re < 1 ∧ 4 ≤ r := by
  have hx : r * (s.re * (1 - s.re)) = 1 := by
    simpa [spectral, hi] using congrArg Complex.re h
  have hp : 0 < s.re * (1 - s.re) :=
    pos_of_mul_pos_right (by rw [hx]; exact zero_lt_one) hr.le
  refine ⟨hx, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg s.re]
  · nlinarith [sq_nonneg (s.re - 1)]
  · nlinarith only [hx, mul_nonneg hr.le (sq_nonneg (2 * s.re - 1))]

private theorem locate (ha : ∀ n, 0 < a n) (hs : Summable (fun n => a n ^ 2))
    (m : ℕ) (s : ℂ) (hz : completed m a s = 0) :
    s.re = 1 / 2 ∨ (s.im = 0 ∧ 0 ≤ s.re ∧ s.re ≤ 1) := by
  rcases (zeros hs m s).mp hz with ⟨_, h | h⟩ | ⟨n, hn⟩
  · simp [h]
  · simp [h]
  have hi := congrArg Complex.im hn
  simp [spectral, (ha n).ne'] at hi
  by_cases h : s.im = 0
  · have hr := realRelation (ha n) h hn
    exact Or.inr ⟨h, hr.2.1.le, hr.2.2.1.le⟩
  · have hf : s.im * (1 - 2 * s.re) = 0 := by linarith
    left
    linarith [(mul_eq_zero.mp hf).resolve_left h]

private theorem pairFinite {r : ℝ} (hr : 0 < r) :
    {s : ℂ | (r : ℂ) * spectral s = 1}.Finite := by
  by_cases hz : ∃ z : ℂ, (r : ℂ) * spectral z = 1
  · obtain ⟨z, hz⟩ := hz
    apply ((Set.finite_singleton (1 - z)).insert z).subset
    intro s hs
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have he : spectral s = spectral z :=
      mul_left_cancel₀ hr' ((show (r : ℂ) * spectral s = 1 from hs).trans hz.symm)
    have h : (s - z) * (s - (1 - z)) = 0 := by
      unfold spectral at he
      rw [show (s - z) * (s - (1 - z)) = z * (1 - z) - s * (1 - s) by ring, he, sub_self]
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero] at h
    exact h
  · push Not at hz
    simp [hz]

private theorem realFinite (ha : ∀ n, 0 < a n) (hs : Summable (fun n => a n ^ 2)) (m : ℕ) :
    {s : ℂ | completed m a s = 0 ∧ s.im = 0}.Finite := by
  have hfinite : {n | 4 ≤ a n}.Finite := by
    have h := hs.tendsto_cofinite_zero.eventually_lt_const (show (0 : ℝ) < 16 by norm_num)
    exact (eventually_cofinite.mp h).subset (fun n (hn : 4 ≤ a n) =>
      show ¬ a n ^ 2 < 16 by nlinarith)
  have hb := hfinite.biUnion (t := fun n => {s : ℂ | (a n : ℂ) * spectral s = 1})
    (fun i _ => pairFinite (ha i))
  refine ((hb.insert 1).insert 0).subset ?_
  intro s h
  rcases (zeros hs m s).mp h.1 with ⟨_, h | h⟩ | ⟨n, hn⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨n, (realRelation (ha n) h.2 hn).2.2.2, hn⟩))

private theorem exceptional (ha : ∀ n, 0 < a n) (hs : Summable (fun n => a n ^ 2)) (m : ℕ) :
    (∃ x : ℝ, 1 / 2 < x ∧ x < 1 ∧ completed m a x = 0) ↔ ∃ n, 4 < a n := by
  constructor
  · rintro ⟨x, hx, hx', hz⟩
    rcases (zeros hs m x).mp hz with ⟨_, h | h⟩ | ⟨n, hn⟩
    · have : x = 0 := by exact_mod_cast h
      linarith
    · have : x = 1 := by exact_mod_cast h
      linarith
    · have hu := (realRelation (ha n) (ofReal_im x) hn).1
      rw [ofReal_re] at hu
      refine ⟨n, ?_⟩
      have hp := mul_pos (ha n) (sq_pos_of_pos (show 0 < 2 * x - 1 by linarith))
      nlinarith only [hp, hu]
  · rintro ⟨n, hn⟩
    let f : ℝ → ℝ := fun x => a n * (x * (1 - x))
    have hc : Continuous f := by unfold f; fun_prop
    have hl : 1 < f (1 / 2) := by unfold f; linarith
    have hr : f 1 < 1 := by simp [f]
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc' (show (1 : ℝ) / 2 ≤ 1 by norm_num)
      hc.continuousOn (show (1 : ℝ) ∈ Icc (f 1) (f (1 / 2)) from ⟨hr.le, hl.le⟩)
    refine ⟨x, hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_, (zeros hs m x).mpr (Or.inr ⟨n, ?_⟩)⟩
    · rintro rfl
      exact hl.ne he.symm
    · rintro rfl
      exact hr.ne he
    · have h := congrArg (fun y : ℝ => (y : ℂ)) he
      simpa [f, spectral] using h

private theorem sample_result :
    (∀ n, 0 < sample n) ∧ Summable (fun n => (sample n) ^ 2) ∧
      completed 0 sample (3 / 4) = 0 ∧ completed 0 sample (1 / 4) = 0 ∧
      completed 0 sample (1 / 2 + I / 2) = 0 := by
  have hs : Summable (fun n => (sample n) ^ 2) := by
    have hg := summable_geometric_of_lt_one (r := ((3 : ℝ) / 8) ^ 2) (by norm_num) (by norm_num)
    refine (hg.mul_left ((16 / 3) ^ 2)).congr fun n => ?_
    simp [sample, mul_pow, ← pow_mul, Nat.mul_comm]
  refine ⟨fun n => mul_pos (by norm_num) (pow_pos (by norm_num) n), hs,
    (zeros hs 0 _).mpr (Or.inr ⟨0, ?_⟩), (zeros hs 0 _).mpr (Or.inr ⟨0, ?_⟩),
    (zeros hs 0 _).mpr (Or.inr ⟨1, ?_⟩)⟩
  · norm_num [sample, spectral]
  · norm_num [sample, spectral]
  · norm_num [sample, spectral]
    ring_nf
    rw [I_sq]
    ring

private theorem symmetry_alone :
    Differentiable ℂ symmetricPolynomial ∧
      (∀ s : ℂ, symmetricPolynomial (1 - s) = symmetricPolynomial s ∧
        symmetricPolynomial (conj s) = conj (symmetricPolynomial s)) ∧
      symmetricPolynomial (1 / 4 + I) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold symmetricPolynomial spectral
    fun_prop
  · intro s
    have hw : spectral (1 - s) = spectral s := by unfold spectral; ring
    constructor
    · simp [symmetricPolynomial, hw]
    · norm_num [symmetricPolynomial, spectral, map_ofNat]
  · have hw : spectral (1 / 4 + I) = 19 / 16 + I / 2 := by
      unfold spectral
      ring_nf
      rw [I_sq]
      ring
    rw [symmetricPolynomial, hw]
    ring_nf
    rw [I_sq]
    ring

end MO72474

open MO72474

theorem OMA.solution : type_of% @OMA.S_mo_72474.main := by
  refine ⟨?_, sample_result, symmetry_alone⟩
  intro m a ha hs
  exact ⟨converge hs, entire hs m, symmetries hs m, zeros hs m, locate ha hs m,
    realFinite ha hs m, exceptional ha hs m⟩
