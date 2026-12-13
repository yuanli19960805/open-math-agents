import OMAStatements.S_mo_427887

/-!
# A two-point lower bound for mixed-loss sparse regression

Source: MathOverflow 427887, https://mathoverflow.net/questions/427887.
Credit: @yuanli19960805.

This uses the two-point testing argument of Le Cam. Let p,r be the
endpoint densities and m the density at the midpoint of their means.
For the penalty t in the statement, completing the square gives
t * m² = p * r. Write D for the distance between the parameters and
B for tD/4. If a and b are the losses at one outcome, then D ≤ a+b.

When p ≤ r, the arithmetic-geometric mean inequality gives
t * m ≤ p + t * r / 4. Multiplying by D and using the triangle inequality
gives 4 * B * m ≤ B * p + B * r + p * a + r * b. The same conclusion
holds for r ≤ p. Integration gives the bound B on the larger of the two
risks. No subtraction of potentially infinite risks is used.
-/

open MeasureTheory WithLp OMA.S_mo_427887
open scoped ENNReal Classical

namespace OMA427887

private lemma scalar_le {p q m t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hm : t * m ^ 2 = p * q) :
    t * m ≤ p + t * q / 4 := by
  have h : (t*m)^2 ≤ (p+t*q/4)^2 := by
    nlinarith [sq_nonneg (p-t*q/4), congrArg (t * ·) hm]
  nlinarith [show 0 ≤ p+t*q/4 by positivity]

private lemma testing {p q m t a b D : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (hm : t * m ^ 2 = p * q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D) (htri : D ≤ a + b) :
    let B := t * D / 4
    (B+B + (B+B)) * m ≤ B * p + B * q + (p * a + q * b) := by
  dsimp
  rcases le_total p q with h|h
  · have h₁ := mul_le_mul_of_nonneg_right (scalar_le hp hq ht hm) hD
    have h₂ := mul_le_mul_of_nonneg_left htri hp
    have h₃ := mul_le_mul_of_nonneg_right h hb
    nlinarith only [h₁,h₂,h₃,show 0 ≤ t * D * p by positivity]
  · have h₁ := mul_le_mul_of_nonneg_right
      (scalar_le hq hp ht (hm.trans (mul_comm p q))) hD
    have h₂ := mul_le_mul_of_nonneg_left htri hq
    have h₃ := mul_le_mul_of_nonneg_right h ha
    nlinarith only [h₁,h₂,h₃,show 0 ≤ t * D * q by positivity]

private lemma testing_enn {p q m t a b D : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (hm : t * m ^ 2 = p * q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D) (htri : D ≤ a + b) :
    let B := ENNReal.ofReal (t * D / 4)
    (B+B + (B+B)) * ENNReal.ofReal m ≤
      B * ENNReal.ofReal p + B * ENNReal.ofReal q +
      (ENNReal.ofReal (p*a) + ENNReal.ofReal (q*b)) := by
  let v := t * D / 4
  have hv : 0 ≤ v := by unfold v; positivity
  have hw := add_nonneg hv hv
  have h := ENNReal.ofReal_le_ofReal (testing hp hq ht hm ha hb hD htri)
  change ENNReal.ofReal ((v+v + (v+v))*m) ≤
    ENNReal.ofReal (v*p+v*q+(p*a+q*b)) at h
  rw [ENNReal.ofReal_mul (add_nonneg hw hw), ENNReal.ofReal_add hw hw,
      ENNReal.ofReal_add hv hv, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (mul_nonneg hv hp) (mul_nonneg hv hq),
      ENNReal.ofReal_add (mul_nonneg hp ha) (mul_nonneg hq hb),
      ENNReal.ofReal_mul hv, ENNReal.ofReal_mul hv] at h
  exact h

private lemma risk_at_least {B U V : ℝ≥0∞} (hf : B ≠ ∞)
    (h : B+B ≤ U+V) : B ≤ max U V := by
  by_contra! hlt
  have hu := (max_lt_iff.mp hlt).1
  have hv := (max_lt_iff.mp hlt).2
  exact (not_lt_of_ge h) <| lt_of_le_of_lt (add_le_add_right hv.le U)
    (ENNReal.add_lt_add_right hf hu)

private lemma one_overlap (c h a b y : ℝ) :
    Real.exp (-c * (a-b)^2 / 2) *
      (Real.exp (-c * (y-(a+b)/2)^2) / h)^2 =
    Real.exp (-c * (y-a)^2) / h * (Real.exp (-c * (y-b)^2) / h) := by
  rw [div_pow, ← mul_div_assoc, div_mul_div_comm, ← sq h,
    ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  congr 2
  push_cast
  ring

private lemma penalty_nonneg {n : ℕ} (σ : ℝ) (a b : Vec n) :
    0 ≤ penalty σ a b := by
  unfold penalty
  split_ifs <;> first | exact Real.exp_nonneg _ | norm_num

private lemma density_nonneg {n : ℕ} (σ : ℝ) (a y : Vec n) :
    0 ≤ density σ a y :=
  Finset.prod_nonneg fun _ _ => div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)

/-- Squaring the midpoint Gaussian density and completing the square
gives the product of the two endpoint densities. -/
private lemma overlap {n : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (a b y : Vec n) :
    penalty σ a b * (density σ (fun i => (a i + b i)/2) y)^2 =
    density σ a y * density σ b y := by
  unfold penalty density
  rw [if_neg hσ, Real.exp_sum, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => one_overlap _ _ _ _ _

private lemma qdist_nonneg {d : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)] (u v : Vec d) :
    0 ≤ qdist q u v := by
  unfold qdist
  exact dist_nonneg

private lemma qdist_tri {d : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)] (u v w : Vec d) :
    qdist q u v ≤ qdist q w u + qdist q w v := by
  unfold qdist
  exact dist_triangle_left _ _ _

private lemma loss_nonneg {d : ℕ} {α : ℝ} (q : ℝ≥0∞) [Fact (1 ≤ q)] (hα : 0 ≤ α)
    (u v : Vec d) : 0 ≤ loss q α u v :=
  add_nonneg (mul_nonneg hα (qdist_nonneg 2 u v)) (qdist_nonneg q u v)

private lemma loss_tri {d : ℕ} {α : ℝ} (q : ℝ≥0∞) [Fact (1 ≤ q)] (hα : 0 ≤ α)
    (u v w : Vec d) : loss q α u v ≤ loss q α w u + loss q α w v := by
  unfold loss
  rw [add_add_add_comm, ← mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (qdist_tri 2 u v w) hα) (qdist_tri q u v w)

private lemma qdist_continuous {d : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)] (v : Vec d) :
    Continuous fun w => qdist q w v :=
  (PiLp.continuous_toLp q (fun _ : Fin d => ℝ)).dist continuous_const

private lemma loss_meas {d : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)] (α : ℝ) (v : Vec d) :
    Measurable fun w => loss q α w v :=
  ((continuous_const.mul (qdist_continuous 2 v)).add (qdist_continuous q v)).measurable

private lemma integrated_testing {E : Type} [MeasurableSpace E] (ν : Measure E)
    (p r m a b : E → ℝ) {t D : ℝ}
    (hp : Measurable p) (hr : Measurable r) (hm : Measurable m) (ha : Measurable a)
    (np : (∫⁻ z, ENNReal.ofReal (p z) ∂ν) = 1)
    (nr : (∫⁻ z, ENNReal.ofReal (r z) ∂ν) = 1)
    (nm : (∫⁻ z, ENNReal.ofReal (m z) ∂ν) = 1)
    (pp : ∀ z, 0 ≤ p z) (pr : ∀ z, 0 ≤ r z) (ht : 0 ≤ t)
    (hid : ∀ z, t * (m z)^2 = p z * r z)
    (pa : ∀ z, 0 ≤ a z) (pb : ∀ z, 0 ≤ b z) (hD : 0 ≤ D)
    (htri : ∀ z, D ≤ a z + b z) :
    ENNReal.ofReal (t * D / 4) ≤ max
      (∫⁻ z, ENNReal.ofReal (p z * a z) ∂ν) (∫⁻ z, ENNReal.ofReal (r z * b z) ∂ν) := by
  let B := ENNReal.ofReal (t * D / 4)
  have hB : B ≠ ∞ := ENNReal.ofReal_ne_top
  have hp' : Measurable (fun z => B * ENNReal.ofReal (p z)) :=
    measurable_const.mul hp.ennreal_ofReal
  have hr' : Measurable (fun z => B * ENNReal.ofReal (r z)) :=
    measurable_const.mul hr.ennreal_ofReal
  have hpr : Measurable (fun z => B * ENNReal.ofReal (p z) + B * ENNReal.ofReal (r z)) :=
    hp'.add hr'
  have hpa : Measurable (fun z => ENNReal.ofReal (p z * a z)) :=
    (hp.mul ha).ennreal_ofReal
  have h : (∫⁻ z, (B+B+(B+B)) * ENNReal.ofReal (m z) ∂ν) ≤
      ∫⁻ z, B * ENNReal.ofReal (p z) + B * ENNReal.ofReal (r z) +
        (ENNReal.ofReal (p z * a z) + ENNReal.ofReal (r z * b z)) ∂ν :=
    lintegral_mono fun z => testing_enn (pp z) (pr z) ht (hid z) (pa z) (pb z) hD (htri z)
  rw [lintegral_const_mul _ hm.ennreal_ofReal, nm, mul_one,
      lintegral_add_left hpr, lintegral_add_left hp',
      lintegral_const_mul _ hp.ennreal_ofReal, np, mul_one,
      lintegral_const_mul _ hr.ennreal_ofReal, nr, mul_one,
      lintegral_add_left hpa] at h
  exact risk_at_least hB ((ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.mpr ⟨hB,hB⟩)).mp h)

private lemma density_meas {n : ℕ} (σ : ℝ) (m : Vec n) :
    Measurable (density σ m) := by
  apply Continuous.measurable
  unfold density
  fun_prop

private lemma density_integral {n : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (m : Vec n) :
    (∫ y, density σ m y) = 1 := by
  let c := (2 * σ^2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let h := Real.sqrt (Real.pi / c)
  have hh : h ≠ 0 := (Real.sqrt_pos_of_pos (div_pos Real.pi_pos hc)).ne'
  let f := fun i : Fin n => fun x : ℝ => Real.exp (-c * (x - m i)^2) / h
  have h1 (i : Fin n) : (∫ x, f i x) = 1 := by
    change (∫ x : ℝ, Real.exp (-c * (x - m i)^2) / h) = 1
    rw [integral_div, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-c * y^2)) (m i),
      integral_gaussian]
    exact div_self hh
  change (∫ y : Fin n → ℝ, ∏ i, f i (y i)) = 1
  rw [integral_fin_nat_prod_volume_eq_prod (E := fun _ : Fin n => ℝ) f]
  exact Finset.prod_eq_one fun i _ => h1 i

private lemma density_total {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {σ : ℝ} (hσ : σ ≠ 0) (m : Vec n) :
    (∫⁻ z : Ω × Vec n, ENNReal.ofReal (density σ m z.2) ∂(μ.prod volume)) = 1 := by
  have h1 := density_integral hσ m
  have hi : Integrable (density σ m) := Integrable.of_integral_ne_zero (h1 ▸ one_ne_zero)
  rw [← lintegral_map (density_meas σ m).ennreal_ofReal measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (density_nonneg σ m)), h1, ENNReal.ofReal_one]

private lemma bound_pair {n d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω × Vec n → Vec d) (hA : Measurable A)
    (X : Matrix (Fin n) (Fin d) ℝ) (σ α : ℝ) (q : ℝ≥0∞)
    (hα : 0 ≤ α) [Fact (1 ≤ q)] (u v : Vec d) :
    ENNReal.ofReal (penalty σ (X.mulVec u) (X.mulVec v) * loss q α u v / 4) ≤
      max (risk μ A X σ α q u) (risk μ A X σ α q v) := by
  by_cases hσ : σ = 0
  · by_cases he : X.mulVec u = X.mulVec v
    · have hu := (loss_meas q α u).comp
        (hA.comp (measurable_id.prodMk (measurable_const (a := X.mulVec v))))
      have h := integrated_testing μ (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun ω => loss q α (A (ω, X.mulVec v)) u)
        (fun ω => loss q α (A (ω, X.mulVec v)) v)
        measurable_const measurable_const measurable_const hu
        (by simp) (by simp) (by simp) (fun _ => zero_le_one) (fun _ => zero_le_one)
        zero_le_one (fun _ => by norm_num) (fun _ => loss_nonneg q hα _ _)
        (fun _ => loss_nonneg q hα _ _) (loss_nonneg q hα u v)
        (fun _ => loss_tri q hα u v _)
      simpa [risk, penalty, hσ, he] using h
    · simp [penalty, hσ, he]
  · simp only [risk, if_neg hσ]
    exact integrated_testing (μ.prod volume)
      (fun z => density σ (X.mulVec u) z.2) (fun z => density σ (X.mulVec v) z.2)
      (fun z => density σ (fun i => (X.mulVec u i + X.mulVec v i)/2) z.2)
      (fun z => loss q α (A z) u) (fun z => loss q α (A z) v)
      ((density_meas _ _).comp measurable_snd) ((density_meas _ _).comp measurable_snd)
      ((density_meas _ _).comp measurable_snd) ((loss_meas q α u).comp hA)
      (density_total μ hσ _) (density_total μ hσ _) (density_total μ hσ _)
      (fun _ => density_nonneg _ _ _) (fun _ => density_nonneg _ _ _)
      (penalty_nonneg _ _ _) (fun _ => overlap hσ _ _ _)
      (fun _ => loss_nonneg q hα _ _) (fun _ => loss_nonneg q hα _ _)
      (loss_nonneg q hα u v) (fun _ => loss_tri q hα u v _)

end OMA427887

open OMA427887 OMA.S_mo_427887

theorem OMA.solution : type_of% @OMA.S_mo_427887.main := by
  intro n d s _ _ _ _ X σ α q hα hq
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  refine iSup_le fun u => iSup_le fun v => iSup_le fun hu => iSup_le fun hv => ?_
  unfold minimax
  refine le_iInf fun Ω => le_iInf fun mΩ => le_iInf fun μ => le_iInf fun hμ =>
    le_iInf fun A => le_iInf fun hA => ?_
  exact (bound_pair μ A hA X σ α q hα u v).trans
    (max_le (le_iSup_of_le u (le_iSup_of_le hu le_rfl))
      (le_iSup_of_le v (le_iSup_of_le hv le_rfl)))
