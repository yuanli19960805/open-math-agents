import OMAStatements.S_mo_123415

/-!
# The pointwise limit of a two-state regulator

Source: https://mathoverflow.net/questions/123415

In companion coordinates w,v the dynamics are w'=v and v'=Tv−Dw+u,
where T and D are the trace and determinant. The output is hw+qv.
Complete the square by taking positive A and B with

  B² = D² + h²/ε,   A² = T² + 2(B−D) + q²/ε.

The accumulated cost plus an explicit quadratic form F has derivative
ε(v'+Av+Bw)². A stable scalar observer gives a sequence of terminal
times along which both states of any finite-cost trajectory tend to
zero. This justifies the endpoint at infinity. A matrix exponential
realizes the minimum and every optimizer satisfies v'+Av+Bw=0 a.e.

If q≠0 the slow decay rate tends to |h/q| while the fast one diverges.
If q=0 a quadratic form decays as exp(−At) and dominates both state
coordinates for small ε. The initial state is preserved at t=0.
-/

namespace OMA.S_mo_123415

open Filter MeasureTheory

private lemma LocAC.plus {f g : ℝ → ℝ} (hf : LocAC f) (hg : LocAC g) :
    LocAC (fun t => f t + g t) :=
  fun s t hs ht => (hf s t hs ht).add (hg s t hs ht)

private lemma LocAC.minus {f g : ℝ → ℝ} (hf : LocAC f) (hg : LocAC g) :
    LocAC (fun t => f t - g t) :=
  fun s t hs ht => (hf s t hs ht).sub (hg s t hs ht)

private lemma LocAC.times {f g : ℝ → ℝ} (hf : LocAC f) (hg : LocAC g) :
    LocAC (fun t => f t * g t) :=
  fun s t hs ht => (hf s t hs ht).mul (hg s t hs ht)

private lemma LocAC.scale {f : ℝ → ℝ} (hf : LocAC f) (c : ℝ) :
    LocAC (fun t => c * f t) :=
  fun s t hs ht => (hf s t hs ht).const_mul c

private lemma LocAC.sqr {f : ℝ → ℝ} (hf : LocAC f) :
    LocAC (fun t => (f t)^2) := by
  simpa only [sq] using hf.times hf

private lemma smooth_ac {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) :
    LocAC f := by
  have hc : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hd t).differentiableAt, (show deriv f = g from funext fun t =>
      (hd t).deriv).symm ▸ hg⟩
  exact fun _ _ _ _ => hc.contDiffOn.absolutelyContinuousOnInterval

private lemma ac_mono {f : ℝ → ℝ} (hf : LocAC f)
    (hd : ∀ᵐ t : ℝ, 0 ≤ t → 0 ≤ deriv f t) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → f s ≤ f t := by
  intro s t hs ht
  rw [← sub_nonneg, ← (hf s t hs ht).integral_deriv_eq_sub]
  apply intervalIntegral.integral_nonneg_of_ae_restrict ht
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  exact hd.mono fun x hx hx' => hx (hs.trans hx'.1)

private lemma ac_const {f : ℝ → ℝ} (hf : LocAC f)
    (hd : ∀ᵐ t : ℝ, 0 ≤ t → HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  obtain ⟨C, hC⟩ := (hf 0 t le_rfl ht).const_of_ae_hasDerivAt_zero
    (hd.mono fun x hx hx' => hx (by rw [Set.uIcc_of_le ht] at hx'; exact hx'.1))
  exact (hC _ (by simp)).trans (hC _ (by simp)).symm

private noncomputable def Plant.tr (P : Plant) := P.a + P.d
private noncomputable def Plant.det (P : Plant) := P.a * P.d - P.b * P.c
private noncomputable def Plant.z (P : Plant) := P.b * P.q - P.d * P.p
private noncomputable def Plant.h (P : Plant) := P.c * P.p - P.a * P.q
private noncomputable def Plant.D (P : Plant) := P.z * P.q - P.h * P.p
private noncomputable def Plant.w (P : Plant) (x y : ℝ) := P.D⁻¹ * (P.q * x - P.p * y)
private noncomputable def Plant.v (P : Plant) (x y : ℝ) := P.D⁻¹ * (P.z * y - P.h * x)

private lemma det_ne {P : Plant} (h : Minimal P) : P.D ≠ 0 := by
  unfold Plant.D Plant.z Plant.h
  exact fun he => h.1 (by linarith)

private lemma undo {P : Plant} (h : Minimal P) (x y : ℝ) :
    P.z * P.w x y + P.p * P.v x y = x ∧ P.h * P.w x y + P.q * P.v x y = y := by
  have hD := det_ne h
  unfold Plant.w Plant.v
  constructor <;> field_simp <;> unfold Plant.D <;> ring

private noncomputable def W (P : Plant) (X : Motion) (t : ℝ) := P.w (X.x t) (X.y t)
private noncomputable def V (P : Plant) (X : Motion) (t : ℝ) := P.v (X.x t) (X.y t)

private lemma coord_ac {P : Plant} {x y ε : ℝ} {X : Motion} (hX : Feasible P x y ε X) :
    LocAC (W P X) ∧ LocAC (V P X) := by
  obtain ⟨-, -, -, hx, hy, -⟩ := hX
  exact ⟨((hx.scale P.q).minus (hy.scale P.p)).scale P.D⁻¹,
         ((hy.scale P.z).minus (hx.scale P.h)).scale P.D⁻¹⟩

private lemma coord_deriv {P : Plant} (h : Minimal P) {x y ε : ℝ} {X : Motion}
    (hX : Feasible P x y ε X) :
    ∀ᵐ t : ℝ, 0 ≤ t →
      HasDerivAt (W P X) (V P X t) t ∧
      HasDerivAt (V P X) (P.tr * V P X t - P.det * W P X t + X.u t) t ∧
      HasDerivAt X.J ((P.h * W P X t + P.q * V P X t)^2 + ε * (X.u t)^2) t := by
  have hD := det_ne h
  obtain ⟨-, -, -, -, -, -, hd⟩ := hX
  filter_upwards [hd] with t ht
  intro ht'
  obtain ⟨hx, hy, hj⟩ := ht ht'
  refine ⟨?_, ?_, ?_⟩
  · convert! (((hx.const_mul P.q).sub (hy.const_mul P.p)).const_mul P.D⁻¹) using 1
    unfold V Plant.v Plant.h Plant.z
    ring
  · convert! (((hy.const_mul P.z).sub (hx.const_mul P.h)).const_mul P.D⁻¹) using 1
    unfold V W Plant.v Plant.w
    field_simp
    unfold Plant.tr Plant.det Plant.D Plant.z Plant.h
    ring
  · unfold W V
    rw [(undo h _ _).2]
    exact hj

/-- A function bounded above at infinity cannot have its derivative
bounded below by a fixed positive number on a whole tail. -/
private lemma small_points {g a : ℝ → ℝ} (hg : LocAC g)
    (hub : ∃ C, ∀ᶠ t in atTop, g t ≤ C)
    (hd : ∀ᵐ t : ℝ, 0 ≤ t → a t ≤ deriv g t) (s δ : ℝ) (hs : 0 ≤ s) (he : 0 < δ) :
    ∃ t : ℝ, s ≤ t ∧ a t < δ := by
  by_contra! hb
  obtain ⟨C, hc⟩ := hub
  obtain ⟨t, ht, hst, hl⟩ := (hc.and ((eventually_ge_atTop s).and
    (eventually_gt_atTop ((C - g s) / δ + s)))).exists
  have hac : LocAC (fun t => δ * t) :=
    smooth_ac (fun t => (hasDerivAt_id' t).const_mul δ) continuous_const
  have hnonneg : 0 ≤ ∫ t in s..t, deriv (fun t => g t - δ * t) t := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hst
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have ha := (hg s t hs hst).ae_differentiableAt
    rw [Set.uIcc_of_le hst] at ha
    filter_upwards [hd, ha] with z hz hdif
    intro hmem
    refine le_trans (b := deriv g z - δ*1) ?_ (le_of_eq ((hdif hmem).hasDerivAt.sub ((hasDerivAt_id' z).const_mul δ)).deriv.symm)
    simp only [mul_one]
    exact sub_nonneg.mpr ((hb z hmem.1).trans (hz (hs.trans hmem.1)))
  rw [((hg.minus hac) s t hs hst).integral_deriv_eq_sub] at hnonneg
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ he] at hl
  linarith

private lemma observer_bound (R S z y u ε : ℝ) (he : 0 < ε) :
    z^2 + y^2 ≤ (1 + 2*R^2 + 2*S^2/ε) * (y^2 + ε*u^2) -
      2 * z * (-z - R*y + S*u) := by
  have h : 2*S^2/ε * (ε*u^2) = 2*S^2*u^2 := by field_simp
  have h₁ : 0 ≤ (1+2*R^2) * (ε*u^2) := by positivity
  have h₂ : 0 ≤ (2*S^2/ε)*y^2 := by positivity
  linarith [sq_nonneg (z + R*y - S*u), sq_nonneg (R*y + S*u)]

/-- A stable scalar observer z gives a terminal subsequence along which
the state vanishes, with no boundary condition imposed at infinity. -/
private lemma terminal_subseq {P : Plant} (h : Minimal P) {x y ε j : ℝ} (he : 0 < ε)
    {X : Motion} (hX : Feasible P x y ε X) (hj : Tendsto X.J atTop (nhds j)) :
    ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧
      Tendsto (fun n => X.x (f n)) atTop (nhds 0) ∧
      Tendsto (fun n => X.y (f n)) atTop (nhds 0) := by
  obtain ⟨-, -, -, hx, hy, hJ, hd⟩ := hX
  let z (t : ℝ) := P.c * X.x t - (P.a + 1) * X.y t
  let R := P.det + P.tr + 1
  let S := P.h - P.q
  let K := 1 + 2*R^2 + 2*S^2/ε
  let g (t : ℝ) := K * X.J t - (z t)^2
  have hz : LocAC z := (hx.scale _).minus (hy.scale _)
  have hg : LocAC g := (hJ.scale K).minus hz.sqr
  have hub : ∃ C, ∀ᶠ t in atTop, g t ≤ C := by
    refine ⟨K*j+1, ?_⟩
    filter_upwards [(hj.const_mul K).eventually (gt_mem_nhds (lt_add_one (K*j)))] with t ht
    exact (sub_le_self _ (sq_nonneg _)).trans (le_of_lt ht)
  have hder : ∀ᵐ t : ℝ, 0 ≤ t → (z t)^2 + (X.y t)^2 ≤ deriv g t := by
    filter_upwards [hd] with t ht
    intro h₀
    obtain ⟨hx', hy', hj'⟩ := ht h₀
    have hz' : HasDerivAt z (-z t - R*X.y t + S*X.u t) t := by
      convert! (hx'.const_mul P.c).sub (hy'.const_mul (P.a+1)) using 1
      unfold z R S Plant.det Plant.tr Plant.h
      ring
    have hG : HasDerivAt g (K*((X.y t)^2 + ε*(X.u t)^2) - 2*z t * (-z t - R*X.y t + S*X.u t)) t := by
      convert! (hj'.const_mul K).sub (hz'.pow 2) using 1
      ring
    rw [hG.deriv]
    simpa [K] using (observer_bound R S (z t) (X.y t) (X.u t) ε he)
  choose f hf hs using fun n : ℕ =>
    small_points hg hub hder (n : ℝ) (1/(n+1:ℝ)) (by positivity) (by positivity)
  have hlim : Tendsto f atTop atTop :=
    tendsto_atTop_mono hf tendsto_natCast_atTop_atTop
  have hzlim : Tendsto (fun n => z (f n)) atTop (nhds 0) := by
    have hsq : Tendsto (fun n => (z (f n))^2) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => sq_nonneg _)
        (fun n => by linarith [hs n, sq_nonneg (X.y (f n))])
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hsq.sqrt)
  have hylim : Tendsto (fun n => X.y (f n)) atTop (nhds 0) := by
    have hsq : Tendsto (fun n => (X.y (f n))^2) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => sq_nonneg _)
        (fun n => by linarith [hs n, sq_nonneg (z (f n))])
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hsq.sqrt)
  refine ⟨f, hlim, ?_, hylim⟩
  simpa [z, h.2] using (hzlim.add (hylim.const_mul (P.a+1))).div_const P.c

private noncomputable def B (P : Plant) (ε : ℝ) :=
  Real.sqrt (P.det^2 + P.h^2 / ε)
private noncomputable def A (P : Plant) (ε : ℝ) :=
  Real.sqrt (P.tr^2 + 2 * (B P ε - P.det) + P.q^2 / ε)

private lemma Bsq (P : Plant) {ε : ℝ} (he : 0 < ε) :
    (B P ε)^2 = P.det^2 + P.h^2 / ε :=
  Real.sq_sqrt (by positivity)

private lemma le_B (P : Plant) {ε : ℝ} (he : 0 < ε) : P.det ≤ B P ε := by
  refine le_of_sq_le_sq ?_ (show 0 ≤ B P ε from Real.sqrt_nonneg _)
  rw [Bsq P he]
  exact le_add_of_nonneg_right (by positivity)

private lemma Asq (P : Plant) {ε : ℝ} (he : 0 < ε) :
    (A P ε)^2 = P.tr^2 + 2 * (B P ε - P.det) + P.q^2 / ε :=
  Real.sq_sqrt (by have := sub_nonneg.mpr (le_B P he); positivity)

private lemma Bpos {P : Plant} (h : Minimal P) {ε : ℝ} (he : 0 < ε) :
    0 < B P ε := by
  apply Real.sqrt_pos.mpr
  by_cases hh : P.h = 0
  · have hn : P.det ≠ 0 := by
      intro hd
      apply mul_ne_zero h.2 (det_ne h)
      have hid : P.c * P.D = -(P.h^2 + P.tr * P.q * P.h + P.det * P.q^2) := by
        unfold Plant.D Plant.h Plant.z Plant.det Plant.tr
        ring
      simp [hid, hd, hh]
    positivity
  · positivity

private lemma Apos {P : Plant} (h : Minimal P) {ε : ℝ} (he : 0 < ε) :
    0 < A P ε := by
  apply Real.sqrt_pos.mpr
  by_cases hq : P.q = 0
  · have hh : P.h ≠ 0 := by
      intro hh
      apply det_ne h
      simp [Plant.D, hq, hh]
    have hlt : P.det < B P ε := by
      have hbs := Bsq P he
      have hp : 0 < P.h^2 / ε := by positivity
      apply lt_of_le_of_ne (le_B P he)
      intro hEq
      rw [← hEq] at hbs
      linarith
    have := sub_pos.mpr hlt
    positivity
  · have := sub_nonneg.mpr (le_B P he)
    positivity

/-- The storage polynomial arising from completion of the square. -/
private noncomputable def F (P : Plant) (ε w v : ℝ) :=
  (ε * (A P ε + P.tr)) * v^2 + (2 * ε * (B P ε - P.det)) * (w*v) +
    (ε * (A P ε * B P ε + P.tr * P.det) - P.h * P.q) * w^2

private lemma F_ac (P : Plant) (ε : ℝ) {w v : ℝ → ℝ} (hw : LocAC w) (hv : LocAC v) :
    LocAC (fun t => F P ε (w t) (v t)) :=
  ((hv.sqr.scale _).plus ((hw.times hv).scale _)).plus (hw.sqr.scale _)

private lemma storage_identity (P : Plant) {ε : ℝ} (he : 0 < ε)
    {w v : ℝ → ℝ} {t u : ℝ} (hw : HasDerivAt w (v t) t)
    (hv : HasDerivAt v (P.tr * v t - P.det * w t + u) t) :
    HasDerivAt (fun s => F P ε (w s) (v s))
      (ε * (P.tr*v t - P.det*w t + u + A P ε * v t + B P ε * w t)^2 -
        ((P.h*w t + P.q*v t)^2 + ε*u^2)) t := by
  have hs₁ : ε * (A P ε)^2 = ε*(P.tr^2 + 2*(B P ε - P.det)) + P.q^2 := by
    rw [Asq P he, mul_add ε, mul_div_cancel₀ _ he.ne']
  have hs₂ : ε * (B P ε)^2 = ε*P.det^2 + P.h^2 := by
    rw [Bsq P he, mul_add ε, mul_div_cancel₀ _ he.ne']
  convert! ((((hv.pow 2).const_mul (ε*(A P ε + P.tr))).add
    ((hw.mul hv).const_mul (2*ε*(B P ε - P.det)))).add
    ((hw.pow 2).const_mul (ε*(A P ε*B P ε + P.tr*P.det) - P.h*P.q))) using 1
  push_cast
  linear_combination (v t)^2 * hs₁ + (w t)^2 * hs₂

private noncomputable def H (P : Plant) (ε : ℝ) (X : Motion) (t : ℝ) :=
  X.J t + F P ε (W P X t) (V P X t)

private lemma H_deriv {P : Plant} (h : Minimal P) {ε x y : ℝ} (he : 0 < ε)
    {X : Motion} (hX : Feasible P x y ε X) :
    ∀ᵐ t : ℝ, 0 ≤ t → HasDerivAt (H P ε X)
      (ε*(P.tr * V P X t - P.det * W P X t + X.u t +
        A P ε * V P X t + B P ε * W P X t)^2) t := by
  filter_upwards [coord_deriv h hX] with t ht
  intro h₀
  obtain ⟨hw, hv, hj⟩ := ht h₀
  convert! hj.add (storage_identity P he hw hv) using 1
  ring

private lemma H_mono {P : Plant} (h : Minimal P) {ε x y : ℝ} (he : 0 < ε)
    {X : Motion} (hX : Feasible P x y ε X) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → H P ε X s ≤ H P ε X t := by
  obtain ⟨hw, hv⟩ := coord_ac hX
  apply ac_mono (hX.2.2.2.2.2.1.plus (F_ac P ε hw hv))
  filter_upwards [H_deriv h he hX] with t ht
  intro h₀
  exact (ht h₀).deriv.symm ▸ mul_nonneg he.le (sq_nonneg _)

/-- A global classical solution for the stable second order equation. -/
private lemma solve_linear (a b w₀ v₀ : ℝ) :
    ∃ w v : ℝ → ℝ, w 0 = w₀ ∧ v 0 = v₀ ∧ LocAC w ∧ LocAC v ∧
      ∀ t, HasDerivAt w (v t) t ∧ HasDerivAt v (-a * v t - b * w t) t := by
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := π₂.prod ((-a) • π₂ - b • π₁)
  let Z (t : ℝ) := NormedSpace.exp (t • M) (w₀, v₀)
  have hZ (t : ℝ) : HasDerivAt Z (M (Z t)) t := by
    simpa [Z] using (hasDerivAt_exp_smul_const' M t).clm_apply
      (hasDerivAt_const t (w₀, v₀))
  let w (t : ℝ) := (Z t).1
  let v (t : ℝ) := (Z t).2
  have hw (t : ℝ) : HasDerivAt w (v t) t :=
    π₁.hasFDerivAt.comp_hasDerivAt t (hZ t)
  have hv (t : ℝ) : HasDerivAt v (-a * v t - b * w t) t :=
    π₂.hasFDerivAt.comp_hasDerivAt t (hZ t)
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  exact ⟨w, v, by simp [w,Z], by simp [v,Z], smooth_ac hw cv,
    smooth_ac hv ((continuous_const.mul cv).sub (continuous_const.mul cw)),
    fun t => ⟨hw t, hv t⟩⟩

private lemma tendsto_zero_sq {ι : Type} {l : Filter ι} {f : ι → ℝ}
    (h : Tendsto (fun i => (f i)^2) l (nhds 0)) : Tendsto f l (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using h.sqrt)

/-- The mechanical energy decreases and is the negative derivative
of a second nonnegative quadratic form, up to a constant factor. -/
private lemma stable_decay {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {w v : ℝ → ℝ} (hw : LocAC w) (hv : LocAC v)
    (hd : ∀ t, HasDerivAt w (v t) t ∧ HasDerivAt v (-a * v t - b * w t) t) :
    Tendsto w atTop (nhds 0) ∧ Tendsto v atTop (nhds 0) := by
  let L (t : ℝ) := (v t)^2 + b * (w t)^2
  let g (t : ℝ) := (-1 : ℝ) * ((v t + (a/2)*w t)^2 + (b + a^2/4) * (w t)^2)
  have hL : LocAC L := hv.sqr.plus (hw.sqr.scale _)
  have hg : LocAC g := ((hv.plus (hw.scale _)).sqr.plus (hw.sqr.scale _)).scale _
  have hneg := ac_mono (hL.scale (-1)) (by
    refine .of_forall fun t _ => ?_
    have hdL : HasDerivAt (fun s => (-1:ℝ) * L s) (2*a*(v t)^2) t := by
      convert! (((hd t).2.pow 2).add (((hd t).1.pow 2).const_mul b)).const_mul (-1) using 1
      ring
    rw [hdL.deriv]
    positivity)
  have hgd : ∀ᵐ t : ℝ, 0 ≤ t → a * L t ≤ deriv g t := by
    refine .of_forall fun t _ => ?_
    have hgd' : HasDerivAt g (a * L t) t := by
      convert! ((((hd t).2.add ((hd t).1.const_mul (a/2))).pow 2).add
        (((hd t).1.pow 2).const_mul (b + a^2/4))).const_mul (-1) using 1
      unfold L
      simp only [Pi.add_apply]
      ring
    exact hgd'.deriv.ge
  have hub : ∃ C, ∀ᶠ t in atTop, g t ≤ C := by
    refine ⟨0, .of_forall fun t => ?_⟩
    unfold g
    simp only [neg_one_mul, neg_nonpos]
    positivity
  have hlim : Tendsto L atTop (nhds 0) := by
    rw [tendsto_order]
    constructor
    · intro c hc
      exact .of_forall fun t => hc.trans_le (by unfold L; positivity)
    · intro c hc
      obtain ⟨s, hs, hsmall⟩ := small_points hg hub hgd 0 (a*c) le_rfl (mul_pos ha hc)
      have hlt := lt_of_mul_lt_mul_left hsmall ha.le
      filter_upwards [eventually_ge_atTop s] with t ht
      linarith [hneg s t hs ht]
  have hblim : Tendsto (fun t => b * (w t)^2) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => by positivity) (fun _ => le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨tendsto_zero_sq ?_, tendsto_zero_sq ?_⟩
  · simpa [hb.ne'] using hblim.div_const b
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => sq_nonneg _) (fun _ => le_add_of_nonneg_right (by positivity))

private lemma F_zero {ι : Type} {l : Filter ι} (P : Plant) (ε : ℝ) {w v : ι → ℝ}
    (hw : Tendsto w l (nhds 0)) (hv : Tendsto v l (nhds 0)) :
    Tendsto (fun i => F P ε (w i) (v i)) l (nhds 0) := by
  simpa [F] using ((((hv.pow 2).const_mul (ε*(A P ε + P.tr))).add
    ((hw.mul hv).const_mul (2*ε*(B P ε - P.det)))).add
    ((hw.pow 2).const_mul (ε*(A P ε*B P ε + P.tr*P.det) - P.h*P.q)))

private lemma constant_ac (c : ℝ) : LocAC (fun _ => c) :=
  smooth_ac (fun t => hasDerivAt_const t c) continuous_const

/-- A stable comparison trajectory with the prescribed initial condition,
attaining the storage value as its total cost. -/
private lemma competitor {P : Plant} (h : Minimal P) {ε : ℝ} (he : 0 < ε) (x y : ℝ) :
    ∃ X : Motion, Feasible P x y ε X ∧
      Tendsto X.J atTop (nhds (F P ε (P.w x y) (P.v x y))) := by
  obtain ⟨w, v, hw₀, hv₀, hw, hv, hd⟩ := solve_linear (A P ε) (B P ε) (P.w x y) (P.v x y)
  let u (t : ℝ) := (P.det - B P ε) * w t - (P.tr + A P ε) * v t
  let x₁ (t : ℝ) := P.z*w t + P.p*v t
  let x₂ (t : ℝ) := P.h*w t + P.q*v t
  let C := F P ε (P.w x y) (P.v x y)
  let J (t : ℝ) := C - F P ε (w t) (v t)
  refine ⟨⟨x₁,x₂,u,J⟩, ?_, ?_⟩
  · refine ⟨by simpa [x₁,hw₀,hv₀] using (undo h x y).1,
      by simpa [x₂,hw₀,hv₀] using (undo h x y).2,
      by simp [J,C,hw₀,hv₀],
      (hw.scale _).plus (hv.scale _), (hw.scale _).plus (hv.scale _),
      (constant_ac C).minus (F_ac P ε hw hv), .of_forall fun t _ => ?_⟩
    obtain ⟨hw',hv'⟩ := hd t
    refine ⟨?_, ?_, ?_⟩
    · convert! (hw'.const_mul P.z).add (hv'.const_mul P.p) using 1
      dsimp [x₁,x₂,u,Plant.z,Plant.h,Plant.det,Plant.tr]
      ring
    · convert! (hw'.const_mul P.h).add (hv'.const_mul P.q) using 1
      dsimp [x₁,x₂,u,Plant.z,Plant.h,Plant.det,Plant.tr]
      ring
    · have hfun : HasDerivAt v (P.tr * v t - P.det * w t + u t) t := by
        convert! hv' using 1
        unfold u
        ring
      convert! (hasDerivAt_const t C).sub (storage_identity P he hw' hfun) using 1
      dsimp [x₂,u]
      ring
  · obtain ⟨hwlim, hvlim⟩ := stable_decay (Apos h he) (Bpos h he) hw hv hd
    change Tendsto J atTop (nhds C)
    simpa [J] using (tendsto_const_nhds (x := C)).sub (F_zero P ε hwlim hvlim)

private lemma cost_lb {P : Plant} (h : Minimal P) {ε x y j : ℝ} (he : 0 < ε)
    {X : Motion} (hX : Feasible P x y ε X) (hj : Tendsto X.J atTop (nhds j))
    {t : ℝ} (ht : 0 ≤ t) : H P ε X t ≤ j := by
  obtain ⟨f, hf, hx, hy⟩ := terminal_subseq h he hX hj
  have hw : Tendsto (fun n => W P X (f n)) atTop (nhds 0) := by
    simpa [W,Plant.w] using ((hx.const_mul P.q).sub (hy.const_mul P.p)).const_mul P.D⁻¹
  have hv : Tendsto (fun n => V P X (f n)) atTop (nhds 0) := by
    simpa [V,Plant.v] using ((hy.const_mul P.z).sub (hx.const_mul P.h)).const_mul P.D⁻¹
  have hlim : Tendsto (fun n => H P ε X (f n)) atTop (nhds j) := by
    simpa [H,Function.comp_def] using (hj.comp hf).add (F_zero P ε hw hv)
  apply ge_of_tendsto hlim
  filter_upwards [hf.eventually (eventually_ge_atTop t)] with n hn
  exact H_mono h he hX t _ ht hn

private lemma initial_H {P : Plant} {ε x y : ℝ} {X : Motion} (hX : Feasible P x y ε X) :
    H P ε X 0 = F P ε (P.w x y) (P.v x y) := by
  simp [H,W,V,hX.1,hX.2.1,hX.2.2.1]

/-- This also gives existence at every strictly positive penalty. -/
private lemma minimizer {P : Plant} (h : Minimal P) {ε : ℝ} (he : 0 < ε) (x y : ℝ) :
    ∃ X : Motion, Optimal P x y ε X ∧ Tendsto X.J atTop (nhds (F P ε (P.w x y) (P.v x y))) := by
  obtain ⟨X, hX, hj⟩ := competitor h he x y
  refine ⟨X, ⟨hX, _, hj, ?_⟩, hj⟩
  intro Y k hY hk
  exact (initial_H hY).symm.trans_le (cost_lb h he hY hk le_rfl)

private def Stable (a b : ℝ) (w v : ℝ → ℝ) : Prop :=
  LocAC w ∧ LocAC v ∧ ∀ᵐ t : ℝ, 0 ≤ t →
    HasDerivAt w (v t) t ∧ HasDerivAt v (-a * v t - b * w t) t

/-- Optimality forces the stable equation almost everywhere. -/
private lemma optimal_stable {P : Plant} (h : Minimal P) {ε x y : ℝ} (he : 0 < ε)
    {X : Motion} (hX : Optimal P x y ε X) : Stable (A P ε) (B P ε) (W P X) (V P X) := by
  obtain ⟨hX, j, hj, hjmin⟩ := hX
  obtain ⟨Y,hY,hk⟩ := minimizer h he x y
  have hb := (hjmin Y _ hY.1 hk).trans_eq (initial_H hX).symm
  have hconst (t : ℝ) (ht : 0 ≤ t) : H P ε X t = H P ε X 0 :=
    ((cost_lb h he hX hj ht).trans hb).antisymm (H_mono h he hX 0 t le_rfl ht)
  obtain ⟨hw, hv⟩ := coord_ac hX
  refine ⟨hw,hv,?_⟩
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [H_deriv h he hX, coord_deriv h hX, hne] with t hH hd hn
  intro h₀
  have heq : H P ε X =ᶠ[nhds t] fun _ => H P ε X 0 := by
    filter_upwards [lt_mem_nhds (h₀.lt_of_ne (Ne.symm hn))] with s hs
    exact hconst s (le_of_lt hs)
  have hz := (hH h₀).unique ((hasDerivAt_const t (H P ε X 0)).congr_of_eventuallyEq heq)
  have hres := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left he.ne')
  refine ⟨(hd h₀).1, ?_⟩
  convert! (hd h₀).2.1 using 1
  linarith

private lemma scalar_solution {f : ℝ → ℝ} {a t : ℝ} (hf : LocAC f)
    (hd : ∀ᵐ s : ℝ, 0 ≤ s → HasDerivAt f (-a * f s) s) (ht : 0 ≤ t) :
    f t = f 0 * Real.exp (-a*t) := by
  have hac : LocAC (fun s => Real.exp (a*s)) :=
    fun _ _ _ _ => ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hder : ∀ᵐ s : ℝ, 0 ≤ s → HasDerivAt (fun x => f x * Real.exp (a*x)) 0 s := by
    filter_upwards [hd] with s hs
    intro h₀
    convert! (hs h₀).mul (((hasDerivAt_id' s).const_mul a).exp) using 1
    ring
  have heq := ac_const (hf.times hac) hder ht
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  simpa using heq

private lemma mode_eq {a b r t : ℝ} {w v : ℝ → ℝ} (hs : Stable a b w v)
    (hr : r * (a-r) = b) (ht : 0 ≤ t) :
    v t + r*w t = (v 0 + r*w 0) * Real.exp (-(a-r)*t) := by
  apply scalar_solution (hs.2.1.plus (hs.1.scale r)) _ ht
  filter_upwards [hs.2.2] with s hd
  intro h₀
  convert! (hd h₀).2.add ((hd h₀).1.const_mul r) using 1
  rw [← hr]
  ring

private lemma modes_formula {a b r t : ℝ} {w v : ℝ → ℝ} (hs : Stable a b w v)
    (hr : r * (a-r) = b) (hgap : a - 2*r ≠ 0) (ht : 0 ≤ t) :
    w t = w 0 * Real.exp (-r*t) +
      ((v 0 + r*w 0) * (Real.exp (-r*t) - Real.exp (-(a-r)*t))) / (a-2*r) ∧
    v t + r*w t = (v 0 + r*w 0) * Real.exp (-(a-r)*t) := by
  have hs₁ := mode_eq hs hr ht
  have hs₂ := mode_eq (r := a-r) hs (by rw [sub_sub_cancel, mul_comm,hr]) ht
  rw [sub_sub_cancel] at hs₂
  refine ⟨?_, hs₁⟩
  rw [← sub_eq_iff_eq_add', eq_div_iff hgap]
  linarith

private abbrev small : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
private lemma positive : ∀ᶠ ε in small, 0 < ε := self_mem_nhdsWithin
private lemma eps_lim : Tendsto (fun ε : ℝ => ε) small (nhds 0) := nhdsWithin_le_nhds

private lemma exp_large {f : ℝ → ℝ} (hf : Tendsto f small atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε => Real.exp (-(f ε)*t)) small (nhds 0) := by
  simpa [Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hf.atTop_mul_const ht)

private lemma scaled_B (P : Plant) :
    Tendsto (fun ε => Real.sqrt ε * B P ε) small (nhds |P.h|) := by
  have h : Tendsto (fun ε => ε * P.det^2 + P.h^2) small (nhds (P.h^2)) := by
    simpa using (eps_lim.mul_const (P.det^2)).add_const (P.h^2)
  have hl := h.sqrt
  rw [Real.sqrt_sq_eq_abs] at hl
  apply hl.congr'
  filter_upwards [positive] with ε he
  rw [B, ← Real.sqrt_mul he.le, mul_add ε, mul_div_cancel₀ _ he.ne']

private lemma scaled_A (P : Plant) :
    Tendsto (fun ε => Real.sqrt ε * A P ε) small (nhds |P.q|) := by
  have h : Tendsto (fun ε => ε * (P.tr^2 - 2*P.det) +
      2*(Real.sqrt ε * (Real.sqrt ε * B P ε)) + P.q^2) small (nhds (P.q^2)) := by
    simpa using ((eps_lim.mul_const (P.tr^2 - 2*P.det)).add
      ((eps_lim.sqrt.mul (scaled_B P)).const_mul 2)).add_const (P.q^2)
  have hl := h.sqrt
  rw [Real.sqrt_sq_eq_abs] at hl
  apply hl.congr'
  filter_upwards [positive] with ε he
  rw [A, ← Real.sqrt_mul he.le, mul_add ε, mul_div_cancel₀ _ he.ne',
    ← mul_assoc (Real.sqrt ε), Real.mul_self_sqrt he.le]
  congr 1
  ring

private lemma A_top {P : Plant} (hq : P.q ≠ 0) : Tendsto (A P) small atTop := by
  have hsq : Tendsto Real.sqrt small small := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using eps_lim.sqrt, positive.mono fun _ h => Real.sqrt_pos.mpr h⟩
  have h := (scaled_A P).pos_mul_atTop (abs_pos.mpr hq)
    (tendsto_inv_nhdsGT_zero.comp hsq)
  apply h.congr'
  filter_upwards [positive] with ε he
  dsimp
  have hn := (Real.sqrt_pos.mpr he).ne'
  field_simp

private lemma root_limit {P : Plant} (hq : P.q ≠ 0) :
    ∃ r : ℝ → ℝ, Tendsto r small (nhds (|P.h| / |P.q|)) ∧
    ∀ᶠ ε in small, r ε * (A P ε - r ε) = B P ε := by
  have ha := A_top hq
  have hba : Tendsto (fun ε => B P ε/A P ε) small (nhds (|P.h| / |P.q|)) := by
    apply ((scaled_B P).div (scaled_A P) (abs_pos.mpr hq).ne').congr'
    filter_upwards [positive] with ε he
    exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr he).ne'
  let d (ε : ℝ) := 1 - 4*(B P ε/A P ε / A P ε)
  have hlim : Tendsto d small (nhds 1) := by
    simpa [d] using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((hba.div_atTop ha).const_mul 4)
  refine ⟨fun ε => (2*(B P ε / A P ε))/(1 + Real.sqrt (d ε)), ?_, ?_⟩
  · have lim := (hba.const_mul 2).div (hlim.sqrt.const_add 1)
      (by norm_num : (1:ℝ) + Real.sqrt 1 ≠ 0)
    convert! lim using 2
    norm_num
  · filter_upwards [hlim.eventually (lt_mem_nhds zero_lt_one),
      ha.eventually (eventually_gt_atTop 0)] with ε hd he
    have hsq := Real.sq_sqrt (show 0 ≤ d ε from (show 0 < d ε from hd).le)
    have hn : 0 < 1 + Real.sqrt (d ε) := by positivity
    have h₁ : (Real.sqrt (d ε))^2 * (A P ε)^2 = (A P ε)^2 - 4*B P ε := by
      rw [hsq]
      unfold d
      field_simp
    field_simp
    linear_combination -(B P ε) * h₁

/-- Direct actuation of the second coordinate. Exactly one decay rate stays
bounded, tending to the absolute value of the transmission zero. -/
private lemma direct_limit {P : Plant} (hq : P.q ≠ 0) {w v : ℝ → ℝ → ℝ}
    {w₀ v₀ : ℝ} (hs : ∀ ε, 0 < ε → w ε 0 = w₀ ∧ v ε 0 = v₀ ∧
       Stable (A P ε) (B P ε) (w ε) (v ε)) {t : ℝ} (ht : 0 < t) :
    let k := |P.h| / |P.q|
    let f := w₀ * Real.exp (-k*t)
    Tendsto (fun ε => w ε t) small (nhds f) ∧
    Tendsto (fun ε => v ε t) small (nhds (-k*f)) := by
  intro k f
  obtain ⟨r, hr, hroot⟩ := root_limit hq
  have ha := A_top hq
  have hg : Tendsto (fun ε => A P ε - 2*r ε) small atTop := by
    simpa [sub_eq_add_neg] using ha.atTop_add (hr.const_mul 2).neg
  have hf : Tendsto (fun ε => A P ε - r ε) small atTop := by
    simpa [sub_eq_add_neg] using ha.atTop_add hr.neg
  have gap : ∀ᶠ ε in small, A P ε - 2*r ε ≠ 0 :=
    (hg.eventually (eventually_gt_atTop 0)).mono fun _ h => ne_of_gt h
  have hid : ∀ᶠ ε in small,
      w ε t = w₀ * Real.exp (-r ε*t) +
        ((v₀ + r ε*w₀) * (Real.exp (-r ε*t) - Real.exp (-(A P ε-r ε)*t))) /
          (A P ε-2*r ε) ∧
      v ε t + r ε*w ε t = (v₀ + r ε*w₀) * Real.exp (-(A P ε-r ε)*t) := by
    filter_upwards [positive, hroot, gap] with ε h₀ hd hn
    obtain ⟨hw, hv, hst⟩ := hs ε h₀
    simpa only [hw, hv] using modes_formula hst hd hn ht.le
  have hl : Tendsto (fun ε => Real.exp (-r ε*t)) small (nhds (Real.exp (-k*t))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hr.neg.mul_const t)
  have he := exp_large hf ht
  have hinit := (hr.mul_const w₀).const_add v₀
  have hwl : Tendsto (fun ε => w ε t) small (nhds f) := by
    have hlim := (hl.const_mul w₀).add ((hinit.mul (hl.sub he)).div_atTop hg)
    rw [add_zero] at hlim
    exact hlim.congr' (hid.mono fun _ h => h.1.symm)
  refine ⟨hwl, ?_⟩
  have hlim := (hinit.mul he).sub (hr.mul hwl)
  rw [mul_zero, zero_sub, ← neg_mul] at hlim
  exact hlim.congr' (hid.mono fun _ h => (eq_sub_iff_add_eq.mpr h.2).symm)

/-- The second coordinate is reached only through the first. -/
private lemma indirect_top {P : Plant} (h : Minimal P) (hq : P.q = 0) :
    Tendsto (A P) small atTop := by
  have hh : P.h ≠ 0 := by
    intro hh
    apply det_ne h
    simp [Plant.D,hq,hh]
  have hdiv : Tendsto (fun ε => P.h^2/ε) small atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (sq_pos_of_ne_zero hh)
  have hb : Tendsto (B P) small atTop := by
    unfold B
    exact Real.tendsto_sqrt_atTop.comp
      (by simpa [add_comm] using hdiv.atTop_add (tendsto_const_nhds (x := P.det^2)))
  have hinner : Tendsto (fun ε => P.tr^2 + 2*(B P ε - P.det) + P.q^2/ε) small atTop := by
    have haux := (hb.atTop_add (tendsto_const_nhds (x := -P.det))).const_mul_atTop zero_lt_two
    simpa [hq, sub_eq_add_neg, add_comm] using haux.atTop_add
      (tendsto_const_nhds (x := P.tr^2))
  exact Real.tendsto_sqrt_atTop.comp hinner

private lemma damped_pow {a : ℝ → ℝ} (ha : Tendsto a small atTop) {t : ℝ}
    (ht : 0 < t) (n : ℕ) :
    Tendsto (fun ε => (a ε)^n * Real.exp (-(a ε)*t)) small (nhds 0) := by
  have hl := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (ha.atTop_mul_const ht)).div_const (t^n)
  rw [zero_div] at hl
  apply hl.congr
  intro ε
  dsimp
  rw [neg_mul, mul_pow]
  field_simp

private noncomputable def M (a b w v : ℝ) := v^2 + a*(v*w) + b*w^2

private lemma M_eq {a b t : ℝ} {w v : ℝ → ℝ} (hs : Stable a b w v) (ht : 0 ≤ t) :
    M a b (w t) (v t) = M a b (w 0) (v 0) * Real.exp (-a*t) := by
  apply scalar_solution ((hs.2.1.sqr.plus ((hs.2.1.times hs.1).scale a)).plus
    (hs.1.sqr.scale b)) _ ht
  filter_upwards [hs.2.2] with s hd
  intro h₀
  obtain ⟨hw,hv⟩ := hd h₀
  convert! (((hv.pow 2).add ((hv.mul hw).const_mul a)).add ((hw.pow 2).const_mul b)) using 1
  ring

private lemma M_bound {a b w v : ℝ} (ha : 1 ≤ a) (hb : 3*a^2 ≤ 8*b) :
    w^2 ≤ 8 * M a b w v ∧ v^2 ≤ 8 * M a b w v := by
  have heq : 8 * M a b w v = 2*(2*v+a*w)^2 + (8*b-2*a^2)*w^2 := by
    unfold M
    ring
  rw [heq]
  have h₁ : 0 ≤ (8*b-3*a^2)*w^2 := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _)
  have h₂ : 0 ≤ (a^2-1)*w^2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  constructor
  · linarith [sq_nonneg (2*v+a*w)]
  · linarith [sq_nonneg (2*v+a*w), sq_nonneg (v+a*w), sq_nonneg v]

private lemma M_lim {P : Plant} (h : Minimal P) (hq : P.q = 0) (w v : ℝ)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε => M (A P ε) (B P ε) w v * Real.exp (-(A P ε)*t))
      small (nhds 0) := by
  have ha := indirect_top h hq
  have hl := (((exp_large ha ht).const_mul (v^2 + (P.det - P.tr^2/2)*w^2)).add
    ((damped_pow ha ht 1).const_mul (v*w))).add ((damped_pow ha ht 2).const_mul (w^2/2))
  simp only [mul_zero, add_zero] at hl
  apply hl.congr'
  filter_upwards [positive] with ε he
  have hsq := Asq P he
  rw [hq] at hsq
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at hsq
  unfold M
  linear_combination w^2/2 * Real.exp (-(A P ε)*t) * hsq

private lemma indirect_limit {P : Plant} (h : Minimal P) (hq : P.q = 0)
    {w v : ℝ → ℝ → ℝ} {w₀ v₀ : ℝ} (hs : ∀ ε, 0 < ε →
      w ε 0 = w₀ ∧ v ε 0 = v₀ ∧ Stable (A P ε) (B P ε) (w ε) (v ε))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε => w ε t) small (nhds 0) ∧ Tendsto (fun ε => v ε t) small (nhds 0) := by
  have hl := (M_lim h hq w₀ v₀ ht).const_mul 8
  rw [mul_zero] at hl
  let g (ε : ℝ) := 8 * (M (A P ε) (B P ε) w₀ v₀ * Real.exp (-(A P ε)*t))
  have hu : ∀ᶠ ε in small, (w ε t)^2 ≤ g ε ∧ (v ε t)^2 ≤ g ε := by
    have ha := indirect_top h hq
    filter_upwards [positive, ha.eventually (eventually_ge_atTop 1),
      ha.eventually (eventually_ge_atTop (4*P.tr^2-8*P.det))] with ε he h₁ h₂
    have hb : 3*(A P ε)^2 ≤ 8*B P ε := by
      have hsq := Asq P he
      simp only [hq,zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at hsq
      nlinarith
    obtain ⟨hw,hv,hst⟩ := hs ε he
    have hbd := M_bound (w := w ε t) (v := v ε t) h₁ hb
    rw [M_eq hst ht.le,hw,hv] at hbd
    exact hbd
  exact ⟨tendsto_zero_sq (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (.of_forall fun _ => sq_nonneg _) (hu.mono fun _ hi => hi.1)),
    tendsto_zero_sq (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (.of_forall fun _ => sq_nonneg _) (hu.mono fun _ hi => hi.2))⟩

private lemma combine {P : Plant} (h : Minimal P) {X : ℝ → Motion} {t w v : ℝ}
    (hw : Tendsto (fun ε => W P (X ε) t) small (nhds w))
    (hv : Tendsto (fun ε => V P (X ε) t) small (nhds v)) :
    Tendsto (fun ε => ((X ε).x t, (X ε).y t)) small
      (nhds (P.z*w + P.p*v, P.h*w + P.q*v)) := by
  have hx := (hw.const_mul P.z).add (hv.const_mul P.p)
  have hy := (hw.const_mul P.h).add (hv.const_mul P.q)
  refine (hx.prodMk_nhds hy).congr fun ε => ?_
  exact Prod.ext (undo h _ _).1 (undo h _ _).2

private lemma result (P : Plant) (h : Minimal P) (x y : ℝ) (X : ℝ → Motion)
    (ho : ∀ ε : ℝ, 0 < ε → Optimal P x y ε (X ε)) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun ε => ((X ε).x t, (X ε).y t)) small (nhds (limitingState P x y t)) := by
  rcases ht.eq_or_lt with h₀ | ht
  · subst t
    simp only [limitingState, if_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [positive] with ε he
    exact Prod.ext (ho ε he).1.1.symm (ho ε he).1.2.1.symm
  have hs (ε : ℝ) (he : 0 < ε) :
      W P (X ε) 0 = P.w x y ∧ V P (X ε) 0 = P.v x y ∧
      Stable (A P ε) (B P ε) (W P (X ε)) (V P (X ε)) :=
    ⟨by simp [W,(ho ε he).1.1,(ho ε he).1.2.1],
     by simp [V,(ho ε he).1.1,(ho ε he).1.2.1],
     optimal_stable h he (ho ε he)⟩
  rw [limitingState,if_neg ht.ne']
  by_cases hq : P.q = 0
  · rw [if_pos hq]
    obtain ⟨hw,hv⟩ := indirect_limit h hq (w := fun ε => W P (X ε))
      (v := fun ε => V P (X ε)) hs ht
    simpa using combine h hw hv
  · rw [if_neg hq]
    obtain ⟨hw,hv⟩ := direct_limit hq (w := fun ε => W P (X ε))
      (v := fun ε => V P (X ε)) hs ht
    convert! combine h hw hv using 2
    apply Prod.ext <;> dsimp [Plant.w, Plant.D, Plant.z, Plant.h] <;> ring

end OMA.S_mo_123415

theorem OMA.solution : type_of% @OMA.S_mo_123415.main :=
  OMA.S_mo_123415.result
