import OMAStatements.S_mo_71603
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! We separate the point-supported terms from an arbitrary locally
integrable contribution by shrinking smooth cutoffs. Two consecutive
Leibniz identities then solve the inhomogeneous first-order equation. -/

namespace SpectralJets

open OMA.S_mo_71603 MeasureTheory Filter Finset
open scoped ContDiff Topology

private noncomputable def bump (q : ℝ) (n : ℕ) : ContDiffBump q :=
  ⟨1 / ((n : ℝ)+1), 2 / ((n : ℝ)+1), by positivity,
    div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

private noncomputable def cut (q : ℝ) (n : ℕ) (x : ℝ) : ℂ := bump q n x

private lemma smooth_cut (q : ℝ) (n : ℕ) : ContDiff ℝ ∞ (cut q n) :=
  Complex.ofRealCLM.contDiff.comp (bump q n).contDiff

private lemma compact_cut (q : ℝ) (n : ℕ) : HasCompactSupport (cut q n) :=
  (bump q n).hasCompactSupport.comp_left Complex.ofReal_zero

private lemma cut_eq (q : ℝ) (n : ℕ) : cut q n =ᶠ[𝓝 q] 1 := by
  filter_upwards [(bump q n).eventuallyEq_one] with x hx
  change bump q n x = 1 at hx
  simp [cut, hx]

private lemma vanish (q : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun n => ∫ x : ℝ, f x * cut q n x) atTop (𝓝 0) := by
  have hz : (0 : ℂ) = ∫ _x : ℝ, (0 : ℂ) := by simp
  rw [hz]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) _ hf.norm
  · intro n
    exact ae_of_all _ (fun x => by
      rw [norm_mul, cut, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (bump q n).nonneg]
      exact mul_le_of_le_one_right (norm_nonneg _) (bump q n).le_one)
  · filter_upwards [volume.ae_ne q] with x hx
    have ht : Tendsto (fun n : ℕ => 2 / ((n : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually_lt_const (dist_pos.mpr hx)] with n hn
    simp [cut, (bump q n).zero_of_le_dist (x := x) hn.le]
  · exact fun n => hf.aestronglyMeasurable.mul (smooth_cut q n).continuous.aestronglyMeasurable

/-- Multiplying the test by cutoffs leaves every derivative at q unchanged.
Both terms represented by functions disappear in the limit. -/
private lemma isolate {D g : ℝ → ℂ} {q : ℝ} {d h : ℂ} {r : ℕ}
    (hD : ContDiff ℝ ∞ D) (hg : LocallyIntegrable g volume)
    (hs : HasCorrection D g q d h r) :
    ∃ c : ℕ → ℂ, ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ →
      (∑ j ∈ range (r+1), c j * iteratedDeriv j (D * φ) q) =
        d * φ q + h * deriv φ q := by
  obtain ⟨v,hv,c,he⟩ := hs
  refine ⟨c, fun φ hφ => ?_⟩
  let ψ := φ * cut q 0
  have hψ : ContDiff ℝ ∞ ψ := hφ.mul (smooth_cut q 0)
  have hc : HasCompactSupport ψ := (compact_cut q 0).mul_left
  have hv' : Integrable (fun p => v p * (D p * ψ p)) :=
    hv.integrable_smul_right_of_hasCompactSupport (hD.continuous.mul hψ.continuous)
      (hc.mul_left (f := D))
  have hg' : Integrable (fun p => g p * ψ p) :=
    hg.integrable_smul_right_of_hasCompactSupport hψ.continuous hc
  have hvlim := (vanish q hv').add_const
    (∑ j ∈ range (r+1), c j * iteratedDeriv j (D * φ) q)
  have hglim := (vanish q hg').const_sub (d * φ q + h * deriv φ q)
  have hh := tendsto_nhds_unique (hvlim.congr' (show
      (fun n => (∫ x, v x * (D x * ψ x) * cut q n x) +
        (∑ j ∈ range (r+1), c j * iteratedDeriv j (D * φ) q)) =ᶠ[atTop]
      (fun n => d * φ q + h * deriv φ q - ∫ x, g x * ψ x * cut q n x) from by
    apply Eventually.of_forall
    intro n
    have hnear : ψ * cut q n =ᶠ[𝓝 q] φ := by
      filter_upwards [cut_eq q 0, cut_eq q n] with x hx hy
      simp [ψ, hx, hy]
    have hDnear : D * (ψ * cut q n) =ᶠ[𝓝 q] D * φ := EventuallyEq.rfl.mul hnear
    have ht := he (ψ * cut q n) (hψ.mul (smooth_cut q n)) hc.mul_right
    simp only [hnear.eq_of_nhds, hnear.deriv_eq, hDnear.iteratedDeriv_eq] at ht
    simpa only [Pi.mul_apply, mul_assoc] using ht)) hglim
  simpa using hh

private lemma first {D φ : ℝ → ℂ} {q : ℝ} {m : ℕ}
    (hD : ContDiff ℝ ∞ D) (hφ : ContDiff ℝ ∞ φ)
    (hz : ∀ i < m, iteratedDeriv i D q = 0) :
    iteratedDeriv m (D * φ) q = iteratedDeriv m D q * φ q := by
  rw [iteratedDeriv_mul (hD.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffAt
    (hφ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffAt,
    sum_range_succ, sum_eq_zero]
  · simp
  · intro i hi
    rw [hz i (mem_range.mp hi), mul_zero, zero_mul]

private lemma second {D φ : ℝ → ℂ} {q : ℝ} {m : ℕ}
    (hD : ContDiff ℝ ∞ D) (hφ : ContDiff ℝ ∞ φ)
    (hz : ∀ i < m, iteratedDeriv i D q = 0) :
    iteratedDeriv (m+1) (D * φ) q =
      ((m : ℂ)+1) * iteratedDeriv m D q * deriv φ q + iteratedDeriv (m+1) D q * φ q := by
  rw [iteratedDeriv_mul (hD.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffAt
    (hφ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffAt,
    sum_range_succ, sum_range_succ, sum_eq_zero]
  · simp [Nat.choose_succ_self_right]
  · intro i hi
    rw [hz i (mem_range.mp hi), mul_zero, zero_mul]

private lemma necessary {D g : ℝ → ℂ} {q : ℝ} {d h : ℂ} {r : ℕ}
    (hD : ContDiff ℝ ∞ D) (hzero : D q = 0) (hg : LocallyIntegrable g volume)
    (hs : HasCorrection D g q d h r) :
    (d = 0 ∧ h = 0) ∨ ∃ m : ℕ, 0 < m ∧ m ≤ r ∧
      (∀ j : ℕ, j < m → iteratedDeriv j D q = 0) ∧ iteratedDeriv m D q ≠ 0 ∧
      (h = 0 ∨ m < r) := by
  classical
  obtain ⟨c,hc⟩ := isolate hD hg hs
  have hh (hz : ∀ i < r, iteratedDeriv i D q = 0) : h = 0 := by
    let φ : ℝ → ℂ := fun x => (x : ℂ) - q
    have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.sub contDiff_const
    have hdφ : deriv φ q = 1 := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
        (Complex.ofRealCLM.hasDerivAt (x := q) |>.sub_const (q : ℂ)).deriv
    have he := hc φ hφ
    rw [sum_eq_zero] at he
    · simpa [hdφ, show φ q = 0 by simp [φ]] using he.symm
    · intro i hi
      have hle : i ≤ r := by simpa using hi
      rw [first hD hφ (fun j hj => hz j (by omega)), show φ q = 0 by simp [φ],
        mul_zero, mul_zero]
  by_cases hx : ∃ i, i ≤ r ∧ iteratedDeriv i D q ≠ 0
  · let m := Nat.find hx
    obtain ⟨hm,hmne⟩ := Nat.find_spec hx
    change m ≤ r at hm
    change iteratedDeriv m D q ≠ 0 at hmne
    have hz (j : ℕ) (hj : j < m) : iteratedDeriv j D q = 0 := by
      by_contra hn
      exact Nat.find_min hx hj ⟨by omega,hn⟩
    have hpos : 0 < m := by
      by_contra! he
      rw [show m = 0 by omega, iteratedDeriv_zero, hzero] at hmne
      contradiction
    refine Or.inr ⟨m,hpos,hm,hz,hmne,?_⟩
    rcases lt_or_eq_of_le hm with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl (hh (heq ▸ hz))
  · push Not at hx
    have he := hc (fun _ => 1) contDiff_const
    refine Or.inl ⟨?_, hh (fun i hi => hx i hi.le)⟩
    rw [sum_eq_zero] at he
    · simpa using he.symm
    · intro i hi
      have hle : i ≤ r := by simpa using hi
      rw [first hD contDiff_const (fun j hj => hx j (by omega)), hx i hle, zero_mul, mul_zero]

private lemma assemble {D g : ℝ → ℂ} {q : ℝ} {d h : ℂ} {r : ℕ}
    (hg0 : ∀ᵐ p ∂volume, D p ≠ 0 ∨ g p = 0)
    (hv : LocallyIntegrable (fun p => -g p / D p) volume)
    (c : ℕ → ℂ) (hc : ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ →
      (∑ j ∈ range (r+1), c j * iteratedDeriv j (D * φ) q) =
        d * φ q + h * deriv φ q) :
    HasCorrection D g q d h r := by
  refine ⟨_,hv,c,fun φ hφ _ => ?_⟩
  have he : (∫ p, -g p / D p * (D p * φ p)) = -(∫ p, g p * φ p) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hg0] with p hp
    rcases hp with hp | hp
    · rw [← mul_assoc, div_mul_cancel₀ _ hp, neg_mul]
    · simp [hp]
  rw [hc φ hφ, he]
  ring

/-- If h ≠ 0 the first available slope coefficient occurs at order m+1.
The value coefficient is then adjusted with a term of order m. -/
private lemma criterion (D g : ℝ → ℂ) (q : ℝ) (d h : ℂ) (r : ℕ)
    (hD : ContDiff ℝ ∞ D) (hzero : D q = 0) (hg : LocallyIntegrable g volume)
    (hg0 : ∀ᵐ p ∂volume, D p ≠ 0 ∨ g p = 0)
    (hv : LocallyIntegrable (fun p => -g p / D p) volume) :
    HasCorrection D g q d h r ↔
      (d = 0 ∧ h = 0) ∨ ∃ m : ℕ, 0 < m ∧ m ≤ r ∧
        (∀ j : ℕ, j < m → iteratedDeriv j D q = 0) ∧ iteratedDeriv m D q ≠ 0 ∧
        (h = 0 ∨ m < r) := by
  refine ⟨necessary hD hzero hg, ?_⟩
  rintro (⟨rfl,rfl⟩ | ⟨m,_,hm,hz,hn,hh⟩)
  · exact assemble hg0 hv (fun _ => 0) (by intros; simp)
  have hmem : m ∈ range (r+1) := by simpa using hm
  let a := iteratedDeriv m D q
  let b := iteratedDeriv (m+1) D q
  have ha : a ≠ 0 := hn
  rcases hh with hh | hlt
  · subst h
    apply assemble hg0 hv (fun j => if j = m then d / a else 0)
    intro φ hφ
    simp only [ite_mul, zero_mul, sum_ite_eq', hmem, if_true, add_zero]
    rw [first hD hφ hz]
    change d / a * (a * φ q) = d * φ q
    rw [← mul_assoc, div_mul_cancel₀ _ ha]
  · let B := h / (((m : ℂ) + 1) * a)
    let A := (d - B*b) / a
    have hmem' : m+1 ∈ range (r+1) := by simpa using hlt
    have hn' : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hA : A*a = d - B*b := div_mul_cancel₀ _ ha
    have hB : B*(((m : ℂ) + 1)*a) = h := div_mul_cancel₀ _ (mul_ne_zero hn' ha)
    apply assemble hg0 hv (fun j => (if j = m then A else 0) + if j = m+1 then B else 0)
    intro φ hφ
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', hmem, hmem', if_true]
    rw [first hD hφ hz, second hD hφ hz]
    change A * (a * φ q) + B * (((m : ℂ)+1) * a * deriv φ q + b * φ q) = _
    rw [← mul_assoc A, hA, mul_add B, ← mul_assoc B (((m : ℂ)+1) * a), hB]
    ring

private lemma free_case (q : ℝ) (d h : ℂ) (r : ℕ) (hh : h ≠ 0) :
    HasCorrection (fun p => (p : ℂ)^2 - (q : ℂ)^2) (fun _ => 0) q d h r ↔
      (if q = 0 then 3 else 2) ≤ r := by
  let D := fun p : ℝ => (p : ℂ)^2 - (q : ℂ)^2
  have hD : ContDiff ℝ ∞ D := (Complex.ofRealCLM.contDiff.pow 2).sub contDiff_const
  have hz : D q = 0 := sub_self _
  have hd : deriv D = fun p : ℝ => 2 * (p : ℂ) := by
    funext p
    have he := ((Complex.ofRealCLM.hasDerivAt (x := p)).fun_pow 2).sub_const ((q : ℂ)^2)
    exact he.deriv.trans (by simp)
  have h1 : iteratedDeriv 1 D q = 2 * (q : ℂ) := by rw [iteratedDeriv_one, hd]
  have h2 : iteratedDeriv 2 D q = 2 := by
    rw [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := q) |>.const_mul (2 : ℂ)).deriv
  rw [criterion D _ q d h r hD hz locallyIntegrable_zero
    (by exact ae_of_all _ (fun _ => Or.inr rfl)) (by simpa using
      (locallyIntegrable_zero (μ := (volume : Measure ℝ)) (ε'' := ℂ)))]
  constructor
  · rintro (⟨_, hfalse⟩ | ⟨m,hm,_,_,hne,hlt⟩)
    · exact (hh hfalse).elim
    have hm' := hlt.resolve_left hh
    split_ifs with hq
    · have hne1 : m ≠ 1 := by
        rintro rfl
        apply hne
        rw [h1, hq]
        simp
      omega
    · omega
  · intro hr
    right
    split_ifs at hr with hq
    · refine ⟨2,by decide, by omega, ?_, h2 ▸ ?_, Or.inr (by omega)⟩
      · intro j hj
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · rw [iteratedDeriv_zero, hz]
        · rw [h1, hq]; simp
      · norm_num
    · refine ⟨1,by decide, by omega, ?_, ?_, Or.inr (by omega)⟩
      · intro j hj
        rw [show j = 0 by omega, iteratedDeriv_zero, hz]
      · rw [h1]
        exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hq)

end SpectralJets

theorem OMA.solution : type_of% @OMA.S_mo_71603.main :=
  ⟨SpectralJets.criterion, SpectralJets.free_case⟩
