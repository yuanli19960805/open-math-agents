import OMAStatements.S_mo_53353

namespace OMA.S_mo_53353

open Filter Topology Real MeasureTheory Set
open scoped ContDiff

noncomputable section

private lemma mean_cos (x : ℝ) :
    (∫ t in Ioc (0 : ℝ) 1, cos (x * t)) = sinc x := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  by_cases hx : x = 0
  · simp [hx]
  rw [intervalIntegral.integral_comp_mul_left cos hx, integral_cos, sinc_of_ne_zero hx]
  simp [div_eq_mul_inv, mul_comm]

private lemma band_pairing (φ : ℝ → ℝ) (h : IntegrableOn φ (Ioi 0)) :
    pairing φ = band φ := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  let f := fun x t : ℝ => cos (x * t) * φ x
  have hφ : Integrable φ μ := h
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    have hc : Continuous (fun p : ℝ × ℝ => cos (p.1 * p.2)) := by fun_prop
    apply (hφ.comp_fst ν).mono (hc.aestronglyMeasurable.mul hφ.aestronglyMeasurable.comp_fst)
    apply ae_of_all
    intro p
    change ‖cos (p.1 * p.2) * φ p.1‖ ≤ ‖φ p.1‖
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)
  unfold pairing band
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_integral_swap hf]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change sinc x * φ x = ∫ t in Ioc (0 : ℝ) 1, cos (x * t) * φ x
    rw [integral_mul_const, mean_cos]

/-- Pairing against exp(-x) sin x is strictly positive, so rescaling
this one smooth integrable test realizes any prescribed value. -/
private lemma all_values (c : ℝ) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Ioi 0) ∧
      IntegrableOn φ (Ioi 0) ∧ pairing φ = c := by
  let ψ := fun x : ℝ => sin x * exp (-x)
  have hψ : IntegrableOn ψ (Ioi 0) := by
    apply (integrableOn_exp_neg_Ioi 0).mono' (by unfold ψ; fun_prop)
    refine ae_of_all _ fun x => ?_
    dsimp [ψ]
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (exp_pos _).le (abs_sin_le_one _)
  have hp : 0 < pairing ψ := by
    unfold pairing
    have hi : IntegrableOn (fun x => sinc x * ψ x) (Ioi 0) := by
      apply hψ.norm.mono' (by unfold ψ; fun_prop)
      exact ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_sinc_le_one _)
    have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun x => sinc x * ψ x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      change 0 ≤ sinc x * (sin x * exp (-x))
      rw [sinc_of_ne_zero hx'.ne', show sin x / x * (sin x * exp (-x)) =
          (sin x)^2 * exp (-x) / x by ring]
      positivity
    rw [setIntegral_pos_iff_support_of_nonneg_ae hn hi]
    have hsub : Ioo (0 : ℝ) π ⊆
        Function.support (fun x => sinc x * ψ x) ∩ Ioi 0 := by
      intro x hx
      have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
      have hx' := hx.1
      refine ⟨?_, hx.1⟩
      change sinc x * (sin x * exp (-x)) ≠ 0
      rw [sinc_of_ne_zero hx'.ne']
      positivity
    exact lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr pi_pos))
      (measure_mono hsub)
  refine ⟨fun x => c / pairing ψ * ψ x, ?_, hψ.const_mul _, ?_⟩
  · unfold ψ
    fun_prop
  · change (∫ x in Ioi (0 : ℝ), sinc x * (c / pairing ψ * ψ x)) = c
    simp_rw [mul_left_comm (sinc _) (c / pairing ψ)]
    rw [integral_const_mul]
    exact div_mul_cancel₀ _ hp.ne'

/-- On a finite x-interval the Laplace representation of 1/x is
absolutely integrable after multiplication by sin x. -/
private lemma integrable_kernel (R : ℝ) :
    Integrable (Function.uncurry (fun x t : ℝ => exp (-x * t) * sin x))
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff (by unfold Function.uncurry; fun_prop)]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx.1) 0).mul_const (sin x)
  · have hi : IntegrableOn (fun x => |sinc x|) (Ioc 0 R) :=
      continuous_sinc.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change |sinc x| = ∫ t in Ioi (0 : ℝ), ‖exp (-x * t) * sin x‖
    simp_rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hx.1),
      sinc_of_ne_zero hx.1.ne', abs_div, abs_of_pos hx.1]
    simp
    ring

private lemma truncated_swap (R : ℝ) (hR : 0 < R) :
    (∫ x in (0 : ℝ)..R, sinc x) =
    ∫ t in Ioi (0 : ℝ), ∫ x in Ioc (0 : ℝ) R, exp (-x * t) * sin x := by
  rw [intervalIntegral.integral_of_le hR.le, ← integral_integral_swap (integrable_kernel R)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hx.1),
    sinc_of_ne_zero hx.1.ne']
  simp
  ring

private lemma damped_sine (R t : ℝ) (hR : 0 < R) :
    (∫ x in Ioc (0 : ℝ) R, exp (-x * t) * sin x) =
    (1 - exp (-R * t) * (cos R + t * sin R)) / (1 + t^2) := by
  let F := fun x => -(exp (-x * t) * (cos x + t * sin x)) / (1 + t^2)
  have hderiv : ∀ x, HasDerivAt F (exp (-x * t) * sin x) x := by
    intro x
    have h := ((((hasDerivAt_id' x).neg.mul_const t).exp.mul
      ((hasDerivAt_cos x).add ((hasDerivAt_sin x).const_mul t))).neg.div_const (1 + t^2))
    unfold F
    convert h using 1 <;> first | rfl | (simp only [Pi.neg_apply, Pi.add_apply]; field_simp; ring)
  rw [← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [F]
  ring

private lemma damped_error (R t : ℝ) (hR : 0 < R) :
    ‖(∫ x in Ioc (0 : ℝ) R, exp (-x * t) * sin x) - (1 + t^2)⁻¹‖ ≤
    exp (-R * t) * 2 := by
  have hb : |cos R + t * sin R| ≤ 2 * (1 + t^2) := by
    calc
      _ ≤ |cos R| + |t| * |sin R| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 + |t| := add_le_add (abs_cos_le_one _)
        (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
      _ ≤ _ := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  rw [damped_sine R t hR, Real.norm_eq_abs,
      show (1 - exp (-R * t) * (cos R + t * sin R)) / (1 + t^2) - (1 + t^2)⁻¹ =
        -(exp (-R * t) * (cos R + t * sin R)) / (1 + t^2) by ring,
      abs_div, abs_neg, abs_mul, abs_of_pos (exp_pos _),
      abs_of_pos (by positivity : 0 < 1 + t^2), div_le_iff₀ (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (exp_pos _).le

/-- The exponential majorant integrates to 2/R. Only the bounded
x-interval was used in the change of integration order. -/
private lemma finite_error (R : ℝ) (hR : 0 < R) :
    |(∫ x in (0 : ℝ)..R, sinc x) - π/2| ≤ 2/R := by
  have hπ : (∫ t in Ioi (0 : ℝ), (1 + t^2)⁻¹) = π/2 := by simp
  have hfi : IntegrableOn
      (fun t => ∫ x in Ioc (0 : ℝ) R, exp (-x * t) * sin x) (Ioi 0) :=
    (integrable_kernel R).integral_prod_right
  have he : IntegrableOn (fun t => exp (-R * t) * 2) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hR) 0).mul_const (2 : ℝ)
  rw [truncated_swap R hR, ← hπ,
      ← integral_sub hfi integrable_inv_one_add_sq.integrableOn, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le he (ae_of_all _ (fun t => damped_error R t hR))).trans
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hR)]
  simp
  ring_nf
  exact le_rfl

private lemma dirichlet :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, sinc x) atTop (𝓝 (π/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [Real.norm_eq_abs]
  exact finite_error R hR

/-- The unsigned integral on each sufficiently large dyadic block is
bounded below by an absolute constant. -/
private lemma block_lower {R : ℝ} (hR : 4 ≤ R) :
    1/8 ≤ ∫ x in R..2*R, |sinc x| := by
  have hpos : 0 < R := by linarith
  have hle : (∫ x in R..2*R, sin x ^ 2) ≤ ∫ x in R..2*R, 2 * R * |sinc x| := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (continuous_const.mul continuous_sinc.abs) _ _)
    intro x hx
    have hx' : 0 < x := hpos.trans_le hx.1
    calc
      _ = |sin x| * |sin x| := by rw [← sq, sq_abs]
      _ ≤ |sin x| := mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
      _ = x * |sinc x| := by
        rw [sinc_of_ne_zero hx'.ne', abs_div, abs_of_pos hx']
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
  rw [integral_sin_sq, intervalIntegral.integral_const_mul] at hle
  have hb : ∀ x : ℝ, |sin x * cos x| ≤ 1 := fun x => by
    rw [abs_mul]
    exact mul_le_one₀ (abs_sin_le_one x) (abs_nonneg _) (abs_cos_le_one x)
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * R by positivity)).mp
  linarith [(abs_le.mp (hb R)).1, (abs_le.mp (hb (2 * R))).2]

private lemma not_absolute : ¬ IntegrableOn (fun x : ℝ => |sinc x|) (Ioi 0) := by
  intro h
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 h
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have h2 := intervalIntegral_tendsto_integral_Ioi 0 h
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2))
  have hz : Tendsto (fun R : ℝ => ∫ x in R..2*R, |sinc x|) atTop (𝓝 0) := by
    have ht := h2.sub h1
    rw [sub_self] at ht
    refine ht.congr' ?_
    filter_upwards with R
    exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
        (continuous_sinc.abs.intervalIntegrable 0 R)
        (continuous_sinc.abs.intervalIntegrable R (2 * R))).symm
  obtain ⟨R, hR, hl⟩ := ((eventually_ge_atTop (4 : ℝ)).and
    (hz.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8)))).exists
  exact (not_lt_of_ge (block_lower hR)) hl

private lemma upper_image : foldUpper '' region = upper := by
  ext p
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hlo, hhi⟩, rfl⟩
    change 0 < x at hx
    change min 0 (sinc x) ≤ y at hlo
    change y ≤ max 0 (sinc x) at hhi
    have hy : |y| ≤ |sinc x| := abs_le.mpr
      ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hlo,
        hhi.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
    have hxy : |x*y| ≤ |sin x| := by
      rw [abs_mul, abs_of_pos hx]
      rw [sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx] at hy
      rw [mul_comm]
      exact (le_div_iff₀ hx).mp hy
    refine ⟨abs_nonneg _, ?_⟩
    change cos x ^ 2 + |x*y| ^ 2 ≤ 1
    calc
      _ ≤ cos x ^ 2 + |sin x| ^ 2 :=
        add_le_add le_rfl (pow_le_pow_left₀ (abs_nonneg _) hxy _)
      _ = 1 := by rw [sq_abs, cos_sq_add_sin_sq]
  · rcases p with ⟨a, b⟩
    rintro ⟨hb, h⟩
    change 0 ≤ b at hb
    change a^2 + b^2 ≤ 1 at h
    have ha : -1 ≤ a ∧ a ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg b]
    let x := arccos a + 2 * π
    have hx : 0 < x := add_pos_of_nonneg_of_pos (arccos_nonneg _) (by positivity)
    have hcos : cos x = a := by unfold x; rw [cos_add_two_pi, cos_arccos ha.1 ha.2]
    have hsin : b ≤ sin x := by
      unfold x
      rw [sin_add_two_pi, sin_arccos]
      exact Real.le_sqrt_of_sq_le (by linarith)
    refine ⟨(x, b / x), ⟨hx, ?_, ?_⟩, ?_⟩
    · exact (min_le_left _ _).trans (div_nonneg hb hx.le)
    · apply le_trans _ (le_max_right _ _)
      change b / x ≤ sinc x
      rw [sinc_of_ne_zero hx.ne']
      exact div_le_div_of_nonneg_right hsin hx.le
    · simp [foldUpper, hcos, mul_div_cancel₀ _ hx.ne', abs_of_nonneg hb]

private lemma quarter_image : foldQuarter '' region = upper ∩ {p | 0 ≤ p.1} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hh : foldUpper q ∈ upper := upper_image ▸ Set.mem_image_of_mem foldUpper hq
    refine ⟨⟨hh.1, ?_⟩, abs_nonneg (cos q.1)⟩
    change |cos q.1| ^ 2 + |q.1 * q.2| ^ 2 ≤ 1
    rw [sq_abs]
    exact hh.2
  · rintro ⟨hp, hpos⟩
    rw [← upper_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    change 0 ≤ cos q.1 at hpos
    exact ⟨q, hq, by simp [foldQuarter, foldUpper, abs_of_nonneg hpos]⟩
end
end OMA.S_mo_53353
open OMA.S_mo_53353
theorem OMA.solution : type_of% @OMA.S_mo_53353.main := by
  refine ⟨?_, all_values, finite_error, dirichlet, not_absolute, ?_, upper_image, ?_, quarter_image⟩
  · intro φ h
    refine ⟨band_pairing φ h, ?_⟩
    intro ε _
    rw [band_pairing φ h, Set.mem_Ioo, abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · unfold foldUpper
    fun_prop
  · unfold foldQuarter
    fun_prop
