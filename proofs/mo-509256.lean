import OMAStatements.S_mo_509256
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
On the double cover, integrate the curvature form and cancel the periodic
seam. For the intrinsic problem, paths to the seam and to the reflected
point give a Poincaré inequality for every twisted section, including
sections with transverse variation. The upper estimate uses cos x.
-/

namespace MobiusBounds

open OMA.S_mo_509256 Real Function Set Filter MeasureTheory
open scoped Topology

private lemma slice {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f)) (t : ℝ) :
    Continuous (f t) :=
  hf.comp (continuous_const.prodMk continuous_id)

private lemma column {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f)) (x : ℝ) :
    Continuous (fun t => f t x) :=
  hf.comp (continuous_id.prodMk continuous_const)

private lemma param {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f)) (a b : ℝ) :
    Continuous (fun t => ∫ x in a..b, f t x) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b

private lemma obstruction (a P : ℝ) (α β : ℝ → ℝ → ℝ) (ha : 0 < a) (hP : 0 < P)
    (hα : Continuous (uncurry (dt α))) (hβ : Continuous (uncurry (dx β)))
    (hder : ∀ t ∈ Icc (-a) a, ∀ x ∈ Icc 0 P,
      DifferentiableAt ℝ (fun s => α s x) t ∧ DifferentiableAt ℝ (β t) x)
    (hper : ∀ t ∈ Icc (-a) a, β t P = β t 0)
    (hedge : ∀ x ∈ Icc 0 P, α a x = 0 ∧ α (-a) x = 0) :
    ¬ (∀ t ∈ Icc (-a) a, ∀ x ∈ Icc 0 P, 0 < dx β t x - dt α t x) := by
  intro hpos
  have haa : -a < a := by linarith
  have ht (t : ℝ) (ht : t ∈ Icc (-a) a) : (∫ x in (0 : ℝ)..P, dt α t x) < 0 := by
    have he : (∫ x in (0 : ℝ)..P, dx β t x) = 0 := by
      have hd (x : ℝ) (hx : x ∈ uIcc 0 P) : DifferentiableAt ℝ (β t) x :=
        (hder t ht x (by rwa [uIcc_of_le hP.le] at hx)).2
      exact (intervalIntegral.integral_deriv_eq_sub hd
        ((slice hβ t).intervalIntegrable _ _)).trans (sub_eq_zero.mpr (hper t ht))
    conv_rhs => rw [← he]
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hP
      (slice hα t).continuousOn (slice hβ t).continuousOn
      (fun x hx => (sub_pos.mp (hpos t ht x (Ioc_subset_Icc_self hx))).le)
      ⟨0,left_mem_Icc.mpr hP.le,sub_pos.mp (hpos t ht 0 (left_mem_Icc.mpr hP.le))⟩
  have hlt : (∫ t in -a..a, ∫ x in (0 : ℝ)..P, dt α t x) < ∫ t in -a..a, (0 : ℝ) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt haa
      (param hα 0 P).continuousOn continuousOn_const
      (fun t ht' => (ht t (Ioc_subset_Icc_self ht')).le)
      ⟨a,right_mem_Icc.mpr haa.le,ht a (right_mem_Icc.mpr haa.le)⟩
  have hi : IntegrableOn (uncurry (dt α)) (uIoc (-a) a ×ˢ uIoc 0 P) := by
    rw [uIoc_of_le haa.le, uIoc_of_le hP.le]
    exact (hα.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := -a) (b := a)).prod (isCompact_Icc (a := 0) (b := P)))).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [intervalIntegral_intervalIntegral_swap hi] at hlt
  have he : (∫ x in (0 : ℝ)..P, ∫ t in -a..a, dt α t x) = ∫ x in (0 : ℝ)..P, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hP.le] at hx
    have hd (t : ℝ) (ht' : t ∈ uIcc (-a) a) : DifferentiableAt ℝ (fun s => α s x) t :=
      (hder t (by rwa [uIcc_of_le haa.le] at ht') x hx).1
    exact (intervalIntegral.integral_deriv_eq_sub hd
      ((column hα x).intervalIntegrable _ _)).trans (by rw [(hedge x hx).1, (hedge x hx).2, sub_zero])
  rw [he] at hlt
  simp at hlt

private lemma cos_pos {a : ℝ} (ha : 0 < a) (hb : a < π/2) : 0 < cos a :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hb⟩

private lemma w_cont (a : ℝ) : Continuous (w a) :=
  continuous_cos.div_const _

private lemma w_bounds {a t : ℝ} (ha : 0 < a) (hb : a < π/2) (ht : t ∈ Icc (-a) a) :
    1 ≤ w a t ∧ w a t ≤ 1 / cos a := by
  have hp := cos_pos ha hb
  have he := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith : a ≤ π)
    (abs_le.mpr ht)
  rw [cos_abs] at he
  exact ⟨(le_div_iff₀ hp).mpr (by simpa using he), div_le_div_of_nonneg_right (cos_le_one _) hp.le⟩

private lemma curvature {a : ℝ} (ha : 0 < a) (hb : a < π/2) :
    w a a = 1 ∧ w a (-a) = 1 ∧
    ∀ t ∈ Icc (-a) a, 0 < w a t ∧ -deriv (deriv (w a)) t / w a t = 1 := by
  have hp := cos_pos ha hb
  have hd : deriv (w a) = fun t => -sin t / cos a :=
    funext (fun t => ((hasDerivAt_cos t).div_const _).deriv)
  refine ⟨div_self hp.ne', by rw [w, cos_neg, div_self hp.ne'], ?_⟩
  intro t ht
  have hw : 0 < w a t := lt_of_lt_of_le zero_lt_one (w_bounds ha hb ht).1
  refine ⟨hw, ?_⟩
  have hd' : deriv (fun t => -sin t / cos a) t = -cos t / cos a :=
    ((hasDerivAt_sin t).neg.div_const (cos a)).deriv
  rw [hd, hd', neg_div (cos a) (cos t), neg_neg]
  exact div_self hw.ne'

/-- Cauchy-Schwarz on a subinterval, with the length bounded by π. -/
private lemma segment {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hlen : b-a ≤ π)
    (hf : Differentiable ℝ f) (hc : Continuous (deriv f)) :
    (f b - f a)^2 ≤ π * ∫ x in a..b, deriv f x ^ 2 := by
  let A := f b - f a
  have hi : (∫ x in a..b, (2*π*A)*deriv f x) ≤ ∫ x in a..b, π^2 * deriv f x^2 + A^2 := by
    apply intervalIntegral.integral_mono_on hab
      ((continuous_const.fun_mul hc).intervalIntegrable _ _)
      (((continuous_const.fun_mul (hc.fun_pow 2)).fun_add continuous_const).intervalIntegrable _ _)
    intro x _
    nlinarith [sq_nonneg (π * deriv f x - A)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
    (fun x _ => hf x) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_add ((continuous_const.fun_mul (hc.fun_pow 2)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hi
  change 2*π*A*A ≤ _ at hi
  apply le_of_mul_le_mul_left _ pi_pos
  change π * A^2 ≤ _
  linarith [mul_le_mul_of_nonneg_right hlen (sq_nonneg A)]

private lemma path {f : ℝ → ℝ} {a b x y : ℝ} (hlen : b-a ≤ π)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hf : Differentiable ℝ f) (hc : Continuous (deriv f)) :
    (f x - f y)^2 ≤ π * ∫ z in a..b, deriv f z ^ 2 := by
  have h (u v : ℝ) (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) :
      (f v - f u)^2 ≤ π * ∫ z in a..b, deriv f z ^ 2 := by
    refine (segment huv (by linarith) hf hc).trans (mul_le_mul_of_nonneg_left ?_ pi_pos.le)
    exact intervalIntegral.integral_mono_interval hu huv hv
      (ae_of_all _ (fun z => sq_nonneg _)) ((hc.pow 2).intervalIntegrable _ _)
  rcases le_total x y with hxy | hyx
  · rw [sub_sq_comm]
    exact h x y hx.1 hy.2 hxy
  · exact h y x hy.1 hx.2 hyx

private noncomputable def X (u : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ x in (0 : ℝ)..π, dx u t x ^ 2

private noncomputable def Y (a : ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) :=
  ∫ t in -a..a, dt u t x ^ 2

private lemma X_cont {u : ℝ → ℝ → ℝ} (hu : Twisted u) : Continuous (X u) :=
  param (f := fun t x => dx u t x^2) (hu.2.1.fun_pow 2) 0 π

private lemma Y_cont {u : ℝ → ℝ → ℝ} (hu : Twisted u) (a : ℝ) : Continuous (Y a u) :=
  param (f := fun x t => dt u t x^2)
    ((hu.2.2.1.comp continuous_swap).fun_pow 2) (-a) a

private lemma X_nn (u : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ X u t :=
  intervalIntegral.integral_nonneg_of_forall pi_pos.le (fun _ => sq_nonneg _)

private lemma Y_nn {a : ℝ} (ha : 0 < a) (u : ℝ → ℝ → ℝ) (x : ℝ) : 0 ≤ Y a u x :=
  intervalIntegral.integral_nonneg_of_forall (by linarith : -a ≤ a) (fun _ => sq_nonneg _)

/-- The values at the two ends of the seam cancel, even for a section
which is neither even nor odd in t. -/
private lemma pointwise {a t x : ℝ} {u : ℝ → ℝ → ℝ} (hu : Twisted u)
    (hb : a < π/2) (ht : t ∈ Icc (-a) a) (hx : x ∈ Icc 0 π) :
    u t x ^ 2 ≤ π * ((X u t + X u (-t)) + Y a u x) := by
  obtain ⟨_,hcx,hct,hdx,hdt,htwist⟩ := hu
  have hm : -t ∈ Icc (-a) a := ⟨neg_le_neg ht.2, by linarith [ht.1]⟩
  have h1 : (u t x - u t 0)^2 ≤ π * X u t :=
    path (by linarith) hx (left_mem_Icc.mpr pi_pos.le) (hdx t) (slice hcx t)
  have h2 : (u (-t) x - u (-t) π)^2 ≤ π * X u (-t) :=
    path (by linarith) hx (right_mem_Icc.mpr pi_pos.le) (hdx (-t)) (slice hcx (-t))
  have h3 : (u t x - u (-t) x)^2 ≤ π * Y a u x :=
    path (f := fun s => u s x) (by linarith) ht hm (fun s => hdt s x) (column hct x)
  have he : u (-t) π = -u t 0 := by simpa using htwist (-t) 0
  rw [he] at h2
  have haux (A B C : ℝ) : (A+B+C)^2 ≤ 4*(A^2+B^2+C^2) := by
    nlinarith [sq_nonneg (A-B), sq_nonneg (B-C), sq_nonneg (C-A),
      sq_nonneg A, sq_nonneg B, sq_nonneg C]
  linarith [haux (u t x - u t 0) (u (-t) x - -u t 0) (u t x - u (-t) x)]

private noncomputable def M (u : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ x in (0 : ℝ)..π, u t x ^ 2

private lemma scaled_w {a t : ℝ} (ha : 0 < a) (hb : a < π/2) (ht : t ∈ Icc (-a) a) :
    cos a * w a t ≤ 1 := by
  rw [mul_comm]
  exact (le_div_iff₀ (cos_pos ha hb)).mp (w_bounds ha hb ht).2

private lemma scaled_slice {a t : ℝ} {u : ℝ → ℝ → ℝ} (hu : Twisted u)
    (ha : 0 < a) (hb : a < π/2) (ht : t ∈ Icc (-a) a) :
    cos a * (w a t * M u t) ≤
      π * (π * (X u t + X u (-t)) + ∫ x in (0 : ℝ)..π, Y a u x) := by
  have hm : 0 ≤ M u t :=
    intervalIntegral.integral_nonneg_of_forall pi_pos.le (fun _ => sq_nonneg _)
  have hi : M u t ≤ ∫ x in (0 : ℝ)..π, π * ((X u t + X u (-t)) + Y a u x) :=
    intervalIntegral.integral_mono_on pi_pos.le (((slice hu.1 t).fun_pow 2).intervalIntegrable _ _)
      ((continuous_const.fun_mul (continuous_const.fun_add (Y_cont hu a))).intervalIntegrable _ _)
      (fun _ hx => pointwise hu hb ht hx)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((Y_cont hu a).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
  rw [← mul_assoc]
  exact (mul_le_of_le_one_left hm (scaled_w ha hb ht)).trans hi

private noncomputable def flat (a : ℝ) (u : ℝ → ℝ → ℝ) :=
  (∫ t in -a..a, X u t) + ∫ x in (0 : ℝ)..π, Y a u x

private lemma scaled_mass {a : ℝ} {u : ℝ → ℝ → ℝ} (hu : Twisted u)
    (ha : 0 < a) (hb : a < π/2) :
    cos a * mass a u ≤ 2 * π^2 * flat a u := by
  have hm : Continuous (M u) := param (f := fun t x => u t x ^ 2) (hu.1.fun_pow 2) 0 π
  have hn : Continuous (fun t => X u (-t)) := (X_cont hu).comp continuous_neg
  have hx := (X_cont hu).fun_add hn
  have hi : (∫ t in -a..a, cos a * (w a t * M u t)) ≤
      ∫ t in -a..a, π * (π * (X u t + X u (-t)) + ∫ x in (0 : ℝ)..π, Y a u x) :=
    intervalIntegral.integral_mono_on (by linarith : -a ≤ a)
      ((continuous_const.fun_mul ((w_cont a).fun_mul hm)).intervalIntegrable _ _)
      ((continuous_const.fun_mul ((continuous_const.fun_mul hx).fun_add continuous_const)).intervalIntegrable _ _)
      (fun _ ht => scaled_slice hu ha hb ht)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((continuous_const.fun_mul hx).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((X_cont hu).intervalIntegrable _ _) (hn.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg, neg_neg,
    intervalIntegral.integral_const, smul_eq_mul] at hi
  have hy : 0 ≤ ∫ x in (0 : ℝ)..π, Y a u x :=
    intervalIntegral.integral_nonneg_of_forall pi_pos.le (Y_nn ha u)
  change cos a * mass a u ≤ _ at hi
  unfold flat
  linarith [mul_nonneg (by linarith : 0 ≤ 2*π - 2*a) (mul_nonneg pi_pos.le hy)]

private lemma angular_integrable {a : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (ha : 0 < a) (hb : a < π/2) :
    IntervalIntegrable (fun t => f t / w a t) volume (-a) a :=
  ContinuousOn.intervalIntegrable_of_Icc (by linarith)
    (hf.continuousOn.div (w_cont a).continuousOn
      (fun _ ht => (zero_lt_one.trans_le (w_bounds ha hb ht).1).ne'))

private lemma scaled_flat {a : ℝ} {u : ℝ → ℝ → ℝ} (hu : Twisted u)
    (ha : 0 < a) (hb : a < π/2) :
    cos a * flat a u ≤ energy a u := by
  have haa : -a ≤ a := by linarith
  rw [flat, mul_add, energy]
  apply add_le_add
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on haa
      ((continuous_const.fun_mul (X_cont hu)).intervalIntegrable _ _)
      (angular_integrable (X_cont hu) ha hb)
    intro t ht
    rw [le_div_iff₀ (zero_lt_one.trans_le (w_bounds ha hb ht).1), mul_right_comm]
    exact mul_le_of_le_one_left (X_nn u t) (scaled_w ha hb ht)
  · rw [← intervalIntegral.integral_const_mul]
    have hc : Continuous (uncurry (fun x t => w a t * dt u t x^2)) :=
      ((w_cont a).comp continuous_snd).fun_mul ((hu.2.2.1.comp continuous_swap).fun_pow 2)
    apply intervalIntegral.integral_mono_on pi_pos.le
      ((continuous_const.fun_mul (Y_cont hu a)).intervalIntegrable _ _)
      ((param hc (-a) a).intervalIntegrable _ _)
    intro x _
    rw [Y, ← intervalIntegral.integral_const_mul]
    have ht := (column hu.2.2.1 x).fun_pow 2
    exact intervalIntegral.integral_mono_on haa
      ((continuous_const.fun_mul ht).intervalIntegrable _ _)
      (((w_cont a).fun_mul ht).intervalIntegrable _ _)
      (fun t h => mul_le_mul_of_nonneg_right
        ((cos_le_one a).trans (w_bounds ha hb h).1) (sq_nonneg _))

private lemma lower {a : ℝ} {u : ℝ → ℝ → ℝ} (hu : Twisted u)
    (ha : 0 < a) (hb : a < π/2) (hm : 0 < mass a u) :
    cos a ^ 2 / (2 * π^2) ≤ energy a u / mass a u := by
  have hp : 0 < 2 * π^2 := by positivity
  rw [div_le_div_iff₀ hp hm]
  linarith [mul_le_mul_of_nonneg_left (scaled_mass hu ha hb) (cos_pos ha hb).le,
    mul_le_mul_of_nonneg_left (scaled_flat hu ha hb) hp.le]

private noncomputable def trial (_ : ℝ) (x : ℝ) := cos x

private lemma trial_dx : dx trial = fun _ x => -sin x :=
  funext (fun _ => funext (fun _ => Real.deriv_cos))

private lemma trial_dt : dt trial = fun _ _ => 0 :=
  funext (fun t => funext (fun x => deriv_const t (cos x)))

private lemma trial_twisted : Twisted trial := by
  refine ⟨continuous_cos.comp continuous_snd, ?_, ?_, fun _ x => differentiable_cos x,
    fun t x => differentiableAt_const _, fun _ x => cos_add_pi x⟩
  · rw [trial_dx]
    exact (continuous_sin.comp continuous_snd).neg
  · rw [trial_dt]
    exact continuous_const

private lemma trial_mass (a : ℝ) : mass a trial = π * sin a / cos a := by
  simp only [mass, trial, integral_cos_sq, sin_zero, sin_pi, mul_zero, sub_zero, zero_add]
  simp only [w, intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    integral_cos, sin_neg]
  ring

private lemma trial_energy {a : ℝ} (ha : 0 < a) (hb : a < π/2) :
    energy a trial ≤ a * π := by
  have hi : (∫ t in -a..a, (π/2) / w a t) ≤ ∫ _ in -a..a, π/2 :=
    intervalIntegral.integral_mono_on (by linarith : -a ≤ a)
      (angular_integrable continuous_const ha hb) (continuous_const.intervalIntegrable _ _)
      (fun t ht => div_le_self (by positivity) (w_bounds ha hb ht).1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  simp only [energy, trial_dx, trial_dt, neg_sq, integral_sin_sq, sin_zero, sin_pi,
    zero_mul, sub_zero, zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero,
    intervalIntegral.integral_zero, add_zero]
  linarith

private lemma bounds {a : ℝ} (ha : 0 < a) (hb : a < π/2) :
    cos a ^ 2 / (2 * π^2) ≤ ground a ∧ ground a ≤ a * cos a / sin a := by
  have hp := cos_pos ha hb
  have hs : 0 < sin a := sin_pos_of_mem_Ioo ⟨ha, by linarith⟩
  have hm : 0 < mass a trial := by rw [trial_mass]; positivity
  let S := {z | ∃ u : ℝ → ℝ → ℝ, Twisted u ∧ 0 < mass a u ∧ z = energy a u / mass a u}
  have ht : energy a trial / mass a trial ∈ S := ⟨trial, trial_twisted, hm, rfl⟩
  have hl : cos a ^ 2 / (2 * π^2) ∈ lowerBounds S := by
    rintro _ ⟨u, hu, hm', rfl⟩
    exact lower hu ha hb hm'
  refine ⟨le_csInf ⟨_, ht⟩ hl, (csInf_le ⟨_, hl⟩ ht).trans ?_⟩
  rw [div_le_iff₀ hm, trial_mass]
  refine (trial_energy ha hb).trans (le_of_eq ?_)
  field_simp

private lemma small (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a < π/2 ∧ 0 < ground a ∧ ground a < ε := by
  have h : Tendsto (fun a : ℝ => a * cos a / sin a) (𝓝[<] (π/2)) (𝓝 0) := by
    have hc : ContinuousAt (fun a : ℝ => a * cos a / sin a) (π/2) :=
      (continuous_id.fun_mul continuous_cos).continuousAt.div continuous_sin.continuousAt
        (by rw [sin_pi_div_two]; exact one_ne_zero)
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [cos_pi_div_two, mul_zero, zero_div] using hc.tendsto
  have hid : Tendsto id (𝓝[<] (π/2)) (𝓝 (π/2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpos : ∀ᶠ a in 𝓝[<] (π/2), 0 < a := hid.eventually_const_lt (by positivity)
  have hlt : ∀ᶠ a in 𝓝[<] (π/2), a < π/2 := self_mem_nhdsWithin
  obtain ⟨a, ha, hb, he⟩ := (hpos.and (hlt.and (h.eventually_lt_const hε))).exists
  obtain ⟨hl, hu⟩ := bounds ha hb
  have hca := cos_pos ha hb
  exact ⟨a, ha, hb, lt_of_lt_of_le (by positivity) hl, hu.trans_lt he⟩

end MobiusBounds

open MobiusBounds in
theorem OMA.solution : type_of% @OMA.S_mo_509256.main := by
  refine ⟨obstruction, ?_, small⟩
  intro a ha hb
  obtain ⟨hr, hl, hk⟩ := curvature ha hb
  exact ⟨hr, hl, hk, bounds ha hb⟩
