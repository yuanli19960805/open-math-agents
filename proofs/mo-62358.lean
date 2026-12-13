import OMAStatements.S_mo_62358

/-!
The principal logarithm supplies a signed jump of πi. Euler's identity
turns the resulting phase into an explicit triangular change of basis.
-/

open OMA.S_mo_62358 Complex

namespace MO62358

private theorem shift_log {z : ℂ} (hz : z ≠ 1) :
    log (1 - z) = log (z - 1) + side z * Real.pi * I := by
  rw [show 1 - z = -(z - 1) by ring, log, log, norm_neg]
  unfold side
  split
  next h =>
    have ha : arg (-(z - 1)) = arg (z - 1) - Real.pi := by
      apply arg_neg_eq_arg_sub_pi_iff.mpr
      simpa using h
    rw [ha, ofReal_sub]
    ring
  next h =>
    have ha : arg (-(z - 1)) = arg (z - 1) + Real.pi := by
      apply arg_neg_eq_arg_add_pi_iff.mpr
      simp only [sub_im, one_im, sub_zero, sub_re, one_re, sub_pos]
      rcases lt_trichotomy z.im 0 with hi | hi | hi
      · exact Or.inl hi
      · refine Or.inr ⟨hi, ?_⟩
        exact lt_of_le_of_ne (not_lt.mp (fun he => h (Or.inr ⟨hi, he⟩)))
          (fun he => hz (Complex.ext he.symm (by simpa using hi)))
      · exact (h (Or.inl hi)).elim
    rw [ha, ofReal_add]
    ring

private theorem factor_change (μ : ℂ) {z : ℂ} (hz : z ≠ 1) :
    prefactor true μ z = phase (side z) μ * prefactor false μ z := by
  simp only [prefactor, if_true, Bool.false_eq_true, if_false]
  rw [cpow_def_of_ne_zero (sub_ne_zero.mpr hz), cpow_def_of_ne_zero (sub_ne_zero.mpr hz.symm),
    shift_log hz, phase, mul_left_comm _ ((1 + z) ^ (μ / 2)), ← exp_add]
  congr 2
  ring

private theorem phase_neg (s μ : ℂ) : phase s (-μ) = (phase s μ)⁻¹ := by
  rw [phase, phase, ← exp_neg]
  congr 1
  ring

private theorem side_cases (z : ℂ) : side z = 1 ∨ side z = -1 := by
  unfold side
  split <;> simp

private theorem phase_sq (s μ : ℂ) (hs : s = 1 ∨ s = -1) :
    phase s μ ^ 2 = cos (μ * Real.pi) + s * I * sin (μ * Real.pi) := by
  unfold phase
  rw [sq, ← exp_add, show s * μ * Real.pi * I / 2 + s * μ * Real.pi * I / 2 =
    (s * (μ * Real.pi)) * I by ring, exp_mul_I]
  rcases hs with rfl | rfl <;> simp [cos_neg, sin_neg] <;> ring

private theorem phase_ne_one (s μ : ℂ) (hs : s = 1 ∨ s = -1)
    (hμ : sin (μ * Real.pi) ≠ 0) : phase s μ ≠ 1 := by
  intro h
  have hp := phase_sq s μ hs
  have hn := phase_sq s (-μ) hs
  rw [phase_neg, h, inv_one, one_pow, neg_mul, cos_neg, sin_neg] at hn
  rw [h, one_pow] at hp
  have hz : s * I * sin (μ * Real.pi) = 0 := by
    apply (mul_eq_zero.mp (show 2 * (s * I * sin (μ * Real.pi)) = 0 by
      linear_combination hn - hp)).resolve_left (by norm_num)
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  exact (mul_ne_zero (mul_ne_zero hs0 I_ne_zero) hμ) hz

private theorem p_change (ν μ : ℂ) {z : ℂ} (hz : z ≠ 1) :
    P true ν μ z = phase (side z) μ * P false ν μ z := by
  rw [P, P, factor_change μ hz, mul_assoc]

private theorem agree_iff (ν μ z : ℂ) (hμ : sin (μ * Real.pi) ≠ 0) (hz : region z) :
    P true ν μ z = P false ν μ z ↔ P false ν μ z = 0 := by
  rw [p_change ν μ hz.1]
  constructor
  · intro h
    by_contra hn
    apply phase_ne_one (side z) μ (side_cases z) hμ
    exact mul_right_cancel₀ hn (by simpa using h)
  · intro h
    rw [h, mul_zero]

private theorem q_change (ν μ : ℂ) (hμ : sin (μ * Real.pi) ≠ 0)
    {z : ℂ} (hz : z ≠ 1) :
    Q true ν μ z = exp (μ * Real.pi * I) / phase (side z) μ *
      (Q false ν μ z + side z * Real.pi * I / 2 * P false ν μ z) := by
  have he : phase (side z) μ ≠ 0 := exp_ne_zero _
  simp only [Q, if_true, Bool.false_eq_true, if_false, p_change ν μ hz,
    p_change ν (-μ) hz, phase_neg]
  have hs := phase_sq (side z) μ (side_cases z)
  generalize Gamma (ν + μ + 1) / Gamma (ν - μ + 1) = r
  field_simp
  rw [hs]
  field_simp [hμ]
  ring

private theorem gamma_regular (μ : ℂ) (hμ : sin (μ * Real.pi) ≠ 0) :
    ∀ n : ℕ, 1 - μ ≠ -n := by
  intro n hn
  apply hμ
  have hm : μ = ((n + 1 : ℕ) : ℂ) := by push_cast; linear_combination -hn
  rw [hm, sin_nat_mul_pi]

private theorem degree_zero (μ : ℂ) (hμ : sin (μ * Real.pi) ≠ 0) :
    P false 0 μ 0 = (Gamma (1 - μ))⁻¹ ∧ P true 0 μ 0 ≠ P false 0 μ 0 := by
  have hc := gamma_regular μ hμ
  have hf : P false 0 μ 0 = (Gamma (1 - μ))⁻¹ := by
    simp only [P, prefactor, Bool.false_eq_true, if_false, add_zero, sub_zero, neg_zero,
      zero_add, one_cpow, one_mul]
    rw [← ordinaryHypergeometric_div_Gamma_eq hc, ordinaryHypergeometric]
    unfold FormalMultilinearSeries.sum
    rw [tsum_eq_single 0]
    · simp only [ordinaryHypergeometricSeries_apply_eq]
      simp
    · intro n hn
      rw [ordinaryHypergeometricSeries_eq_zero_of_neg_nat _ _ _ (k := 0) (by simp)
        (Nat.pos_of_ne_zero hn)]
      simp
  refine ⟨hf, ?_⟩
  have hn : P false 0 μ 0 ≠ 0 := hf.symm ▸ inv_ne_zero (Gamma_ne_zero hc)
  exact fun h => hn ((agree_iff 0 μ 0 hμ (by norm_num [region])).mp h)

private theorem same_span {U : Set ℂ} {p q p' q' : ℂ → ℂ} {a b c : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hp : ∀ z ∈ U, p' z = a * p z)
    (hq : ∀ z ∈ U, q' z = b * (q z + c * p z)) (f : ℂ → ℂ) :
    generated U p q f ↔ generated U p' q' f := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨(x - y * c) / a, y / b, ?_⟩
    intro z hz
    rw [h z hz, hp z hz, hq z hz]
    field_simp
    ring
  · rintro ⟨x, y, h⟩
    refine ⟨x * a + y * b * c, y * b, ?_⟩
    intro z hz
    rw [h z hz, hp z hz, hq z hz]
    ring

private theorem solves_of_generated {ν μ : ℂ} {U : Set ℂ} {p q f : ℂ → ℂ}
    (hU : IsOpen U) (hp : solves ν μ U p) (hq : solves ν μ U q)
    (hf : generated U p q f) : solves ν μ U f := by
  obtain ⟨g, h, hp⟩ := hp
  obtain ⟨k, l, hq⟩ := hq
  obtain ⟨a, b, hf⟩ := hf
  refine ⟨fun z => a * g z + b * k z, fun z => a * h z + b * l z, ?_⟩
  intro z hz
  obtain ⟨hp₁, hp₂, ep⟩ := hp z hz
  obtain ⟨hq₁, hq₂, eq⟩ := hq z hz
  refine ⟨?_, (hp₂.const_mul a).add (hq₂.const_mul b), ?_⟩
  · apply ((hp₁.const_mul a).add (hq₁.const_mul b)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hf w hw
  · rw [hf z hz]
    linear_combination a * ep + b * eq

private theorem solves_iff {ν μ : ℂ} {U : Set ℂ} {p q p' q' : ℂ → ℂ}
    (hU : IsOpen U) (h : ∀ f, generated U p q f ↔ generated U p' q' f) :
    (solves ν μ U p ∧ solves ν μ U q) ↔ (solves ν μ U p' ∧ solves ν μ U q') := by
  have first (u v : ℂ → ℂ) : generated U u v u := ⟨1, 0, by simp⟩
  have second (u v : ℂ → ℂ) : generated U u v v := ⟨0, 1, by simp⟩
  constructor
  · rintro ⟨hp, hq⟩
    exact ⟨solves_of_generated hU hp hq ((h _).mpr (first p' q')),
      solves_of_generated hU hp hq ((h _).mpr (second p' q'))⟩
  · rintro ⟨hp, hq⟩
    exact ⟨solves_of_generated hU hp hq ((h _).mp (first p q)),
      solves_of_generated hU hp hq ((h _).mp (second p q))⟩

end MO62358

open MO62358

theorem OMA.solution : type_of% @OMA.S_mo_62358.main := by
  refine ⟨fun μ _ hz => factor_change μ hz, fun ν μ _ hz => p_change ν μ hz.1,
    agree_iff, degree_zero, ?_⟩
  intro ν μ hμ _ _
  refine ⟨fun z hz => q_change ν μ hμ hz.1, ?_⟩
  intro U s hU hs
  have ha : phase s μ ≠ 0 := exp_ne_zero _
  have hb : exp (μ * Real.pi * I) / phase s μ ≠ 0 := div_ne_zero (exp_ne_zero _) ha
  have hp (z : ℂ) (hz : z ∈ U) : P true ν μ z = phase s μ * P false ν μ z := by
    rw [p_change _ _ (hs z hz).1.1, (hs z hz).2]
  have hq (z : ℂ) (hz : z ∈ U) :
      Q true ν μ z = exp (μ * Real.pi * I) / phase s μ *
        (Q false ν μ z + s * Real.pi * I / 2 * P false ν μ z) := by
    rw [q_change _ _ hμ (hs z hz).1.1, (hs z hz).2]
  have hh := same_span ha hb hp hq
  exact ⟨hh, solves_iff hU hh⟩
