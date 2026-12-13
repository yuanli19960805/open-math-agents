import OMAStatements.S_mo_285000

open OMA.S_mo_285000
open MeasureTheory Filter Topology

namespace OMA.Mo285000

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} {a k : ℝ}

/-- The inverse survival transform is decreasing. -/
lemma threshold (ha : 0 < a) (hk : 0 < k)
    {u x : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hx : 0 ≤ x) :
    x < a * (-Real.log u) ^ k⁻¹ ↔ u < survival a k x := by
  have hn := neg_nonneg.mpr (Real.log_nonpos hu.le hu')
  rw [← div_lt_iff₀' ha, ← Real.rpow_lt_rpow_iff (div_nonneg hx ha.le)
      (Real.rpow_nonneg hn _) hk, Real.rpow_inv_rpow hn hk.ne', survival,
      ← Real.log_lt_iff_lt_exp hu]
  constructor <;> intro h <;> linarith

lemma joint (ha : 0 < a) (hk : 0 < k) {U : ℕ → Ω → ℝ}
    (hU : UniformInputs μ U) (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    μ.real {ω | ∀ i ∈ s, x i < marks a k U i ω} = ∏ i ∈ s, survival a k (x i) := by
  have hq : ∀ i ∈ s, 0 ≤ survival a k (x i) ∧ survival a k (x i) ≤ 1 := by
    intro i hi
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (Real.rpow_nonneg (div_nonneg (hx i hi) ha.le) _))⟩
  rw [← hU.2.2 s (fun i => survival a k (x i)) hq]
  congr 1
  ext ω
  exact forall_congr' fun i => forall_congr' fun hi =>
    threshold ha hk (hU.2.1 i ω).1 (hU.2.1 i ω).2 (hx i hi)

lemma mark_law (ha : 0 < a) (hk : 0 < k) {U : ℕ → Ω → ℝ}
    (hU : UniformInputs μ U) (i : ℕ) : Weibull μ a k (marks a k U i) := by
  refine ⟨?_, fun x hx => ?_⟩
  · exact measurable_const.mul ((Real.continuous_rpow_const (inv_nonneg.mpr hk.le)).measurable.comp
      (Real.measurable_log.comp (hU.1 i)).neg)
  · simpa using joint ha hk hU {i} (fun _ => x) (fun _ _ => hx)

lemma increment {Y : ℕ → Ω → ℝ} (hY : ∀ i, Weibull μ a k (Y i))
    (t : ℝ) (ht : 0 ≤ t) :
    Weibull μ a k (fun ω => driver Y (t + 1) ω - driver Y t ω) := by
  simpa [driver, Nat.floor_add_one ht, Finset.sum_range_succ] using hY ⌊t⌋₊

/-- Repeating a single mark preserves every one-step law but changes a bivariate probability. -/
lemma distinct (ha : 0 < a) (hk : 0 < k) {U : ℕ → Ω → ℝ}
    (hU : UniformInputs μ U) :
    ∃ V : ℕ → Ω → ℝ, (∀ i, Weibull μ a k (V i)) ∧
      μ.real {ω | a < marks a k U 0 ω ∧ a < marks a k U 1 ω} ≠
        μ.real {ω | a < V 0 ω ∧ a < V 1 ω} := by
  refine ⟨fun _ => marks a k U 0, fun _ => mark_law ha hk hU 0, ?_⟩
  have h₁ : μ.real {ω | a < marks a k U 0 ω ∧ a < marks a k U 1 ω} =
      survival a k a * survival a k a := by
    simpa [sq] using joint ha hk hU {0, 1} (fun _ => a) (fun _ _ => ha.le)
  have h₂ : survival a k a < 1 := by
    rw [survival, div_self ha.ne', Real.one_rpow, Real.exp_lt_one_iff]
    norm_num
  simp only [and_self, h₁, (mark_law ha hk hU 0).2 _ ha.le]
  exact (mul_lt_of_lt_one_right (Real.exp_pos _) h₂).ne

noncomputable def postJump (φ : ℕ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) (x₀ : ℝ)
    (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => x₀
  | n + 1 => fun ω =>
    let z := φ n (postJump φ G x₀ Y n ω) (n + 1)
    z + G (n + 1) z * Y n ω

lemma construct {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (F G : ℝ → ℝ → ℝ) (x₀ : ℝ) (φ : ℕ → ℝ → ℝ → ℝ)
    (hφ : SolvesDrift F φ) (hG : ∀ t, Measurable (G t)) :
    ∃ X, JumpSolution F G x₀ Y X := by
  have hm (n : ℕ) : Measurable (postJump φ G x₀ Y n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have hz := (hφ.1 n (n + 1)).comp ih
      exact hz.add (((hG (n + 1)).comp hz).mul (hY n))
  refine ⟨fun n t ω => φ n (postJump φ G x₀ Y n ω) t,
    fun n t => (hφ.1 n t).comp (hm n), ?_, ?_⟩
  · intro ω
    simpa [postJump] using (hφ.2 0 x₀).1
  intro n ω
  refine ⟨(hφ.2 n _).2.1, (hφ.2 n _).2.2, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one, postJump] using
    (hφ.2 (n+1) (postJump φ G x₀ Y (n+1) ω)).1

lemma simple_centered {ℱ : ℝ → MeasurableSpace Ω} {W : ℝ → Ω → ℝ}
    (hℱ : ∀ s, ℱ s ≤ mΩ) (hW : ∀ t, Integrable (W t) μ)
    (hc : ∀ s t, s < t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      (∫ ω in A, W t ω - W s ω ∂μ) = 0)
    {S : Ω → ℝ} (hS : PredictableSum ℱ W S) :
    Integrable S μ ∧ (∫ ω, S ω ∂μ) = 0 := by
  obtain ⟨n, s, t, c, A, h, hs⟩ := hS
  let D := fun i => fun ω => W (t i) ω - W (s i) ω
  have hm (i : Fin n) : MeasurableSet (A i) := hℱ (s i) _ (h i).2
  have hi (i : Fin n) : Integrable (fun ω => c i * (A i).indicator (D i) ω) μ :=
    (((hW (t i)).sub (hW (s i))).indicator (hm i)).const_mul _
  rw [funext hs]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_indicator (hm i),
    hc _ _ (h i).1 (A i) (h i).2, mul_zero]

variable [IsProbabilityMeasure μ]

lemma cdf {Y : Ω → ℝ} (h : Weibull μ a k Y) {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | Y ω ≤ x} = 1 - survival a k x := by
  rw [← h.2 x hx, ← show {ω | x < Y ω}ᶜ = {ω | Y ω ≤ x} by ext; simp]
  rw [measureReal_compl (measurableSet_lt measurable_const h.1)]
  simp [Measure.real]

lemma positive (hk : 0 < k) {Y : Ω → ℝ} (h : Weibull μ a k Y) : ∀ᵐ ω ∂μ, 0 < Y ω := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  simpa [not_lt, survival, Real.zero_rpow hk.ne'] using cdf h (le_refl 0)

lemma impossible (hk : 0 < k) (ℱ : ℝ → MeasurableSpace Ω) (W : ℝ → Ω → ℝ)
    (_ : Monotone ℱ) (hℱ : ∀ s, ℱ s ≤ mΩ) (hW : ∀ t, Integrable (W t) μ)
    (hc : ∀ s t, s < t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      (∫ ω in A, W t ω - W s ω ∂μ) = 0)
    (Y : Ω → ℝ) (hY : Weibull μ a k Y) : ¬ IntegralLimit μ ℱ W Y := by
  rintro ⟨hi,S,hs,ht⟩
  have hn : ‖∫ ω, Y ω ∂μ‖ ≤ 0 := by
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    obtain ⟨hsn,hz⟩ := simple_centered hℱ hW hc (hs n)
    have h := norm_integral_le_integral_norm (μ := μ) (fun ω => Y ω - S n ω)
    rwa [integral_sub hi hsn, hz, sub_zero] at h
  have hp := positive hk hY
  have h₀ := (integral_eq_zero_iff_of_nonneg_ae
    (show 0 ≤ᵐ[μ] Y from hp.mono (fun _ h => h.le)) hi).mp (norm_le_zero_iff.mp hn)
  obtain ⟨ω,hω,hω'⟩ := (hp.and h₀).exists
  exact hω.ne' hω'

/-- A small sum forces at least half of the marks to be small.
The estimate needs only the marginal laws. -/
lemma euler_bound (hk : 0 < k) (Y : ℕ → Ω → ℝ) (hY : ∀ i, Weibull μ a k (Y i))
    (M : ℝ) (hM : 0 < M) (n : ℕ) (hn : 0 < n) :
    μ.real {ω | euler Y n ω ≤ M} ≤ 2 * (1 - survival a k (2 * M / Real.sqrt n)) := by
  let t := 2 * M / Real.sqrt n
  let A := {ω | euler Y n ω ≤ M}
  let B := fun i => {ω | Y i ω ≤ t}
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr := Real.sqrt_pos.mpr hn'
  have ht : 0 < t := div_pos (by positivity) hr
  have he : (n : ℝ) * t = 2 * M * Real.sqrt n := by
    unfold t
    rw [mul_div_assoc', mul_comm (n : ℝ), mul_div_assoc, Real.div_sqrt]
  have hA : MeasurableSet A := measurableSet_le
    (((Finset.range n).measurable_fun_sum fun i _ => (hY i).1).div measurable_const)
    measurable_const
  have hB (i : ℕ) : MeasurableSet (B i) := measurableSet_le (hY i).1 measurable_const
  have hI : Integrable (1 : Ω → ℝ) μ := integrable_const 1
  have hb (i : ℕ) (_ : i ∈ Finset.range n) := hI.indicator (hB i)
  have hcount : (fun ω => (n : ℝ) * A.indicator (1 : Ω → ℝ) ω) ≤ᵐ[μ]
      (fun ω => 2 * ∑ i ∈ Finset.range n, (B i).indicator (1 : Ω → ℝ) ω) := by
    have hpos := ae_all_iff.mpr fun i => positive hk (hY i)
    filter_upwards [hpos] with ω hω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      have hsum := (div_le_iff₀ hr).mp (show (∑ i ∈ Finset.range n, Y i ω) / Real.sqrt n ≤ M from h)
      have hp : (∑ _ ∈ Finset.range n, t) ≤
          ∑ i ∈ Finset.range n, (Y i ω + t * (B i).indicator (1 : Ω → ℝ) ω) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : ω ∈ B i
        · rw [Set.indicator_of_mem hi, Pi.one_apply, mul_one]
          exact le_add_of_nonneg_left (hω i).le
        · rw [Set.indicator_of_notMem hi, mul_zero, add_zero]
          exact le_of_not_ge hi
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum] at hp
      apply le_of_mul_le_mul_left _ ht
      linarith
    · rw [Set.indicator_of_notMem h, mul_zero]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
      by_cases hi : ω ∈ B i <;> simp [Set.indicator, hi]
  have hprob := integral_mono_ae ((hI.indicator hA).const_mul _)
    ((integrable_finsetSum _ hb).const_mul _) hcount
  rw [integral_const_mul, integral_indicator_one hA, integral_const_mul,
    integral_finsetSum _ hb] at hprob
  have hmeas (i : ℕ) : (∫ ω, (B i).indicator (1 : Ω → ℝ) ω ∂μ) =
      1 - survival a k t := (integral_indicator_one (hB i)).trans (cdf (hY i) ht.le)
  simp_rw [hmeas, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hprob
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_left_comm]
  exact hprob

lemma escape (hk : 0 < k) (Y : ℕ → Ω → ℝ)
    (hY : ∀ i, Weibull μ a k (Y i)) (M : ℝ) (hM : 0 < M) :
    Tendsto (fun n => μ.real {ω | euler Y n ω ≤ M}) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2 * M / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hc : Continuous (fun t => 2 * (1 - survival a k t)) := by
    unfold survival
    exact continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp
      ((Real.continuous_rpow_const hk.le).comp (continuous_id.div_const a)).neg))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    ((eventually_gt_atTop 0).mono fun n hn => euler_bound hk Y hY M hM n hn) ?_
  simpa [Function.comp_def, survival, Real.zero_rpow hk.ne'] using hc.continuousAt.tendsto.comp ht

/-- At a small enough threshold the CDF with scale b dominates the square of the
CDF with scale a. This works for all positive shapes, including the exponential case. -/
lemma small_threshold {b : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    ∃ x : ℝ, 0 < x ∧ (1 - survival a k x) ^ 2 < 1 - survival b k x := by
  let r := (a / b) ^ k
  let t := min (1 / 2) (r / 2)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos ha hb) _
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have h1 : t ≤ 1 / 2 := min_le_left _ _
  have h2 : t ≤ r / 2 := min_le_right _ _
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have hrt : 2 * t ^ 2 ≤ r * t := by nlinarith
  have hneg : (Real.exp (r * t))⁻¹ < 1 - t ^ 2 := by
    have hp : 0 < r * t + 1 := by positivity
    refine lt_of_le_of_lt ((inv_le_inv₀ (Real.exp_pos _) hp).mpr (Real.add_one_le_exp _)) ?_
    rw [← one_div, div_lt_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left ht2 (mul_nonneg hr.le ht.le), sq_pos_of_pos ht]
  have hleft : (1 - Real.exp (-t)) ^ 2 ≤ t ^ 2 :=
    (sq_le_sq₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))) ht.le).mpr
      (by linarith [Real.add_one_le_exp (-t)])
  have hu := Real.rpow_pos_of_pos ht k⁻¹
  refine ⟨a * t ^ k⁻¹, mul_pos ha hu, ?_⟩
  have hdiv : a * t ^ k⁻¹ / b = (a / b) * t ^ k⁻¹ := by ring
  unfold survival
  rw [mul_div_cancel_left₀ _ ha.ne', hdiv, Real.mul_rpow (div_pos ha hb).le hu.le,
      Real.rpow_inv_rpow ht.le hk.ne']
  change _ < 1 - Real.exp (-(r * t))
  rw [Real.exp_neg (r * t)]
  linarith

lemma no_rescaling (ha : 0 < a) (hk : 0 < k)
    (Y Z : Ω → ℝ) (hy : Weibull μ a k Y) (hz : Weibull μ a k Z)
    (hpair : ∀ x : ℝ, 0 ≤ x →
      μ.real {ω | Y ω ≤ x ∧ Z ω ≤ x} = μ.real {ω | Y ω ≤ x} * μ.real {ω | Z ω ≤ x})
    (b : ℝ) (hb : 0 < b) : ¬ Weibull μ b k (fun ω => Y ω + Z ω) := by
  intro hsum
  obtain ⟨x, hx, hlt⟩ := small_threshold ha hb hk
  have hsub : {ω | Y ω + Z ω ≤ x} ≤ᵐ[μ] {ω | Y ω ≤ x ∧ Z ω ≤ x} := by
    filter_upwards [positive hk hy, positive hk hz] with ω hω hω'
    intro h
    exact ⟨(le_add_of_nonneg_right hω'.le).trans h, (le_add_of_nonneg_left hω.le).trans h⟩
  have hh : μ.real {ω | Y ω + Z ω ≤ x} ≤ μ.real {ω | Y ω ≤ x ∧ Z ω ≤ x} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  rw [cdf hsum hx.le, hpair x hx.le, cdf hy hx.le, cdf hz hx.le, ← sq] at hh
  exact hlt.not_ge hh

end OMA.Mo285000

open OMA.Mo285000

theorem OMA.solution : type_of% @OMA.S_mo_285000.main := by
  intro Ω mΩ μ hμ a k ha hk
  refine ⟨?_, impossible hk, no_rescaling ha hk, escape hk⟩
  intro U hU
  have hlaw := mark_law ha hk hU
  exact ⟨hlaw, joint ha hk hU, increment hlaw, distinct ha hk hU,
    construct (fun i => (hlaw i).1)⟩
