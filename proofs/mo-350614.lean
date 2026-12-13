import OMAStatements.S_mo_350614

open OMA.S_mo_350614
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace OMA.Mo350614

lemma two_times (x d h : ℝ) : d / h * x - x * (d / h) = 0 ∧ ordered x d h = d ^ 2 / h := by
  unfold ordered
  constructor <;> ring

lemma moments (v : ℝ≥0) (hv : 0 < v) :
    (∫ d, d ∂gaussianReal 0 v) = 0 ∧
    (∀ x : ℝ, (∫ d, ordered x d v ∂gaussianReal 0 v) = 1) ∧
    (∫ d, (d / (v : ℝ)) ^ 2 ∂gaussianReal 0 v) = (v : ℝ)⁻¹ := by
  have hv' := (NNReal.coe_pos.mpr hv).ne'
  have hs := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hs
  simp only [sub_zero] at hs
  refine ⟨integral_id_gaussianReal, ?_, ?_⟩
  · intro x
    simp_rw [fun d => (two_times x d v).2, integral_div, hs, div_self hv']
  · simp_rw [div_pow, integral_div, hs]
    field_simp

lemma small_ball (v : ℝ≥0) (hv : 0 < v) (M : ℝ) (hM : 0 ≤ M) :
    (gaussianReal 0 v).real (Icc (-M * v) (M * v)) ≤
      (2 * M / Real.sqrt (2 * Real.pi)) * Real.sqrt v := by
  have hv' := NNReal.coe_pos.mpr hv
  let B := Icc (-M * v) (M * v)
  have h : ∀ x ∈ B, gaussianPDFReal 0 v x ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    intro x _
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hi := setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
    (integrableOn_const (show volume B ≠ ⊤ by simp [B, Real.volume_Icc])) measurableSet_Icc h
  rw [Measure.real, gaussianReal_apply_eq_integral _ hv.ne',
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine hi.trans ?_
  have hmax : 0 ≤ M * v - -M * v := by nlinarith
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left hmax, smul_eq_mul,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have hr : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv'
  have hp : 0 < Real.sqrt (2 * Real.pi) := by positivity
  apply le_of_eq
  field_simp
  nlinarith [Real.sq_sqrt hv'.le]

/-- Independence across nested increments is neither true nor needed here. -/
lemma no_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : ℕ → ℝ≥0) (d : ℕ → Ω → ℝ)
    (hv : ∀ n, 0 < v n) (hv0 : Tendsto v atTop (𝓝 0))
    (hd : ∀ n, Measurable (d n)) (hlaw : ∀ n, μ.map (d n) = gaussianReal 0 (v n)) :
    ∀ᵐ ω ∂μ, ¬ ∃ L : ℝ, Tendsto (fun n => d n ω / v n) atTop (𝓝 L) := by
  have hu : ∀ᵐ ω ∂μ, ∀ M N : ℕ, ¬ ∀ n ≥ N, |d n ω / v n| ≤ (M : ℝ) := by
    refine ae_all_iff.mpr fun M => ae_all_iff.mpr fun N => ?_
    let A := {ω | ∀ n ≥ N, |d n ω / v n| ≤ (M : ℝ)}
    rw [ae_iff]
    simp only [not_not]
    change μ A = 0
    rw [← measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    have ht : Tendsto (fun n => (2 * (M : ℝ) / Real.sqrt (2 * Real.pi)) * Real.sqrt (v n))
        atTop (𝓝 0) := by
      simpa using (((Real.continuous_sqrt.comp NNReal.continuous_coe).continuousAt.tendsto.comp
        hv0).const_mul (2 * (M : ℝ) / Real.sqrt (2 * Real.pi)))
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine le_trans ?_ (small_ball (v n) (hv n) M (by positivity))
    rw [← hlaw n, Measure.real, Measure.real, Measure.map_apply (hd n) measurableSet_Icc]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro ω hω
    have hr := NNReal.coe_pos.mpr (hv n)
    have he := hω n hn
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_le, ← neg_mul] at he
    exact he
  filter_upwards [hu] with ω hω
  rintro ⟨L,hL⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (|L| + 1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hL 1 zero_lt_one)
  refine hω M N (fun n hn => ?_)
  have h := hN n hn
  rw [Real.dist_eq] at h
  have habs := abs_sub_abs_le_abs_sub (d n ω / v n) L
  linarith

variable {ι : Type*} [Fintype ι]
variable (π : ι → ℝ) (p : ι → ι → ℝ) (q : ι → ℝ) (h : ℝ)

lemma velocity (hs : Stationary π p) (hh : 0 < h) (i : ι) :
    (∑ j, reversed π p i j) = 1 ∧
    P π p q h 1 i = ((∑ j, p i j * (q j - q i)) / h -
      (∑ j, reversed π p i j * (q i - q j)) / h) / 2 := by
  have hp := (hs.1 i).ne'
  constructor
  · unfold reversed
    rw [← Finset.sum_div, hs.2.2.2.2, div_self hp]
  · rw [P, Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [edge, reversed, Pi.one_apply]
    field_simp
    ring

omit [Fintype ι] in
lemma symmetric (i j : ι) : edge π p i j = edge π p j i := by
  rw [edge, edge, add_comm]

lemma dot_P (hs : Stationary π p) (hh : 0 < h) (f g : ι → ℝ) :
    dot π f (P π p q h g) =
      (∑ i, ∑ j, edge π p i j * (q j - q i) * f i * g j) / h := by
  rw [dot, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp := hs.1 i
  field_simp

lemma skew (hs : Stationary π p) (hh : 0 < h) (f g : ι → ℝ) :
    dot π f (P π p q h g) = -dot π g (P π p q h f) := by
  rw [dot_P π p q h hs hh, dot_P π p q h hs hh, ← neg_div, Finset.sum_comm,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [symmetric π p j i]
  ring

lemma commutator (f : ι → ℝ) (i : ι) :
    bracket π p q h f i = (∑ j, edge π p i j * (q j - q i) ^ 2 * f j) / (h * π i) := by
  rw [bracket, P, P, ← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Q]
  ring

lemma weighted_cs (hp : ∀ i, 0 < π i) (f g : ι → ℝ) :
    dot π f g ^ 2 ≤ (∑ i, π i * f i ^ 2) * ∑ i, π i * g i ^ 2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (π i) * f i) (fun i => Real.sqrt (π i) * g i)
  have he (i : ι) : Real.sqrt (π i) * f i * (Real.sqrt (π i) * g i) = π i * f i * g i := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hp i).le, mul_assoc]
  simp_rw [he, mul_pow, fun i => Real.sq_sqrt (hp i).le] at cs
  exact cs

lemma bracket_expectation (hs : Stationary π p) (hh : 0 < h) (f : ι → ℝ) (a : ℝ) :
    dot π f (bracket π p q h f) =
      -2 * dot π (fun i => (q i - a) * f i) (P π p q h f) := by
  have he : dot π f (bracket π p q h f) =
      dot π f (P π p q h (Q q f)) - dot π (Q q f) (P π p q h f) := by
    unfold dot
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bracket, Q]
    ring
  have hz := skew π p q h hs hh f f
  have hc : dot π (fun i => (q i - a) * f i) (P π p q h f) =
      dot π (Q q f) (P π p q h f) - a * dot π f (P π p q h f) := by
    unfold dot
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Q]
    ring
  rw [he, hc, skew π p q h hs hh f (Q q f)]
  have hzero : dot π f (P π p q h f) = 0 := by linarith
  rw [hzero]
  ring

lemma uncertainty (hs : Stationary π p) (hh : 0 < h) (f : ι → ℝ) (a : ℝ) :
    (dot π f (bracket π p q h f)) ^ 2 ≤
      4 * varianceAt π q f a * energy π p q h f := by
  rw [bracket_expectation π p q h hs hh f a, mul_pow, varianceAt, energy, mul_assoc]
  norm_num
  exact weighted_cs π hs.1 (fun i => (q i - a) * f i) (P π p q h f)

lemma average_edge :
    (∑ i, ∑ j, edge π p i j * (q j - q i) ^ 2) =
      ∑ i, ∑ j, π i * p i j * (q j - q i) ^ 2 := by
  have he (i j : ι) : edge π p i j * (q j - q i) ^ 2 =
      (π i * p i j * (q j - q i) ^ 2 + π j * p j i * (q i - q j) ^ 2) / 2 := by
    rw [edge]
    ring
  have hs : (∑ i, ∑ j, π j * p j i * (q i - q j) ^ 2) =
      ∑ i, ∑ j, π i * p i j * (q j - q i) ^ 2 := Finset.sum_comm
  simp_rw [he, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hs]
  ring

lemma rate_eq (hs : Stationary π p) (hh : 0 < h) :
    dot π 1 (bracket π p q h 1) = rate π p q h := by
  rw [dot, rate, ← average_edge π p q, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [commutator]
  simp only [Pi.one_apply, mul_one]
  have hp := hs.1 i
  field_simp

lemma stationary_bound (hs : Stationary π p) (hh : 0 < h) :
    rate π p q h ^ 2 ≤ 4 * varianceAt π q 1 (∑ i, π i * q i) * energy π p q h 1 := by
  rw [← rate_eq π p q h hs hh]
  exact uncertainty π p q h hs hh 1 _

lemma mean_zero (hs : Stationary π p) (hh : 0 < h) :
    (∑ i, π i * P π p q h 1 i) = 0 := by
  have he := skew π p q h hs hh 1 1
  simp only [dot, Pi.one_apply, mul_one] at he
  linarith

lemma equality_case :
    ∃ (π : Fin 2 → ℝ) (p : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → ℝ),
      Stationary π p ∧ rate π p q 1 = 1 ∧
      rate π p q 1 ^ 2 = 4 * varianceAt π q 1 (∑ i, π i * q i) * energy π p q 1 1 := by
  refine ⟨fun _ => 1 / 2, fun i j => if i = j then 0 else 1, fun i => ↑i.val, ?_⟩
  norm_num [Stationary, rate, varianceAt, energy, P, edge, Fin.forall_fin_two, Fin.sum_univ_two]

end OMA.Mo350614

open OMA.Mo350614

theorem OMA.solution : type_of% @OMA.S_mo_350614.main := by
  refine ⟨two_times, moments, no_limit, ?_, equality_case⟩
  intro ι inst π p q h hs hh
  exact ⟨velocity π p q h hs hh, skew π p q h hs hh, commutator π p q h,
    uncertainty π p q h hs hh, mean_zero π p q h hs hh,
    rate_eq π p q h hs hh, stationary_bound π p q h hs hh⟩
