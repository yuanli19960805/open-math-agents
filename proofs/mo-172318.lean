import OMAStatements.S_mo_172318
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Two freely transported beams have velocities near 0 and N. Their velocity
width is N⁻⁸ and their height is N⁵. Put matching peaks of height N⁸ into
the collision kernel at ±N. The test sees the slow beam for a time of
order N⁻¹ while it overlaps the fast one. This makes the two collision
averages separately diverge, even though their difference is exactly zero.
-/

namespace BeamExample

open OMA.S_mo_172318 Set MeasureTheory
open scoped ContDiff ENNReal
noncomputable section

def B : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
def b (N a v : ℝ) := B ((v - a) * N^8)
def A (N v : ℝ) := N^8 * (b N N v + b N (-N) v)
def p (N v : ℝ) := N^5 * (b N 0 v + b N N v)
def g (N : ℝ) := velocity N (p N)
def J (N a : ℝ) := Icc (a - 2 / N^8) (a + 2 / N^8)

variable {N : ℝ}

lemma pos (h : 1 ≤ N) : 0 < N := by linarith

lemma width (h : 1 ≤ N) : 1 / N^8 ≤ 1 :=
  (div_le_iff₀ (pow_pos (pos h) 8)).mpr (by simpa using (one_le_pow₀ h : 1 ≤ N^8))

lemma b_C (N a : ℝ) : ContDiff ℝ ∞ (b N a) := by
  exact B.contDiff.comp (f := fun x : ℝ => (x-a)*N^8) (by fun_prop)

lemma b_nn (N a v : ℝ) : 0 ≤ b N a v := B.nonneg
lemma b_le (N a v : ℝ) : b N a v ≤ 1 := B.le_one

lemma b_one (h : 1 ≤ N) {a v : ℝ} (hv : |v-a| ≤ 1/N^8) : b N a v = 1 := by
  apply B.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by positivity : 0 ≤ N^8)]
  exact (le_div_iff₀ (pow_pos (pos h) 8)).mp hv

lemma b_zero (h : 1 ≤ N) {a v : ℝ} (hv : 2/N^8 ≤ |v-a|) : b N a v = 0 := by
  apply B.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by positivity : 0 ≤ N^8)]
  exact (div_le_iff₀ (pow_pos (pos h) 8)).mp hv

lemma b_out (h : 1 ≤ N) (a : ℝ) : ∀ v ∉ J N a, b N a v = 0 := by
  intro v hv
  apply b_zero h
  by_contra! hh
  exact hv ⟨by linarith [(abs_lt.mp hh).1], by linarith [(abs_lt.mp hh).2]⟩

lemma b_cpt (h : 1 ≤ N) (a : ℝ) : HasCompactSupport (b N a) :=
  HasCompactSupport.intro isCompact_Icc (b_out h a)

lemma b_int (h : 1 ≤ N) (a : ℝ) : Integrable (b N a) :=
  (b_C N a).continuous.integrable_of_hasCompactSupport (b_cpt h a)

lemma b_mass (h : 1 ≤ N) (a : ℝ) : (∫ v, b N a v) ≤ 4/N^8 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (b_out h a)]
  refine (setIntegral_mono_on (b_int h a).integrableOn
    (g := fun _ => (1:ℝ)) (continuous_const.integrableOn_Icc) measurableSet_Icc
    (fun v _ => b_le N a v)).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
  exact max_le (by apply le_of_eq; ring) (by positivity)

lemma A_C (N : ℝ) : ContDiff ℝ ∞ (A N) :=
  contDiff_const.mul ((b_C N N).add (b_C N (-N)))

lemma A_nn (N v : ℝ) : 0 ≤ A N v :=
  mul_nonneg (by positivity) (add_nonneg (b_nn _ _ _) (b_nn _ _ _))

lemma A_le (N v : ℝ) : A N v ≤ 2*N^8 := by
  rw [A, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith [b_le N N v, b_le N (-N) v]) (by positivity)

lemma A_even (N v : ℝ) : A N (-v) = A N v := by
  unfold A b
  rw [show (-v-N)*N^8 = -((v - -N)*N^8) by ring,
    show (-v - -N)*N^8 = -((v-N)*N^8) by ring, B.neg, B.neg, add_comm]

lemma A_gap (h : 1 ≤ N) (v : ℝ) (hv : |v| ≤ N-2) : A N v = 0 := by
  have hh : 2/N^8 ≤ 2 := by rw [div_le_iff₀ (by positivity : 0 < N^8)]; linarith [one_le_pow₀ h (n := 8)]
  rw [A, b_zero h (a := N) (v := v) (by linarith [(abs_le.mp hv).2, neg_le_abs (v-N)]),
    b_zero h (a := -N) (v := v) (by linarith [(abs_le.mp hv).1, le_abs_self (v - -N)])]
  simp

lemma A_mass (h : 1 ≤ N) : (∫ v, A N v) ≤ 8 := by
  unfold A
  rw [integral_const_mul, integral_add (b_int h _) (b_int h _)]
  refine (mul_le_mul_of_nonneg_left (add_le_add (b_mass h N) (b_mass h (-N)))
    (by positivity : 0 ≤ N^8)).trans ?_
  have hN := pos h
  apply le_of_eq
  field_simp
  ring

lemma p_C (N : ℝ) : ContDiff ℝ ∞ (p N) :=
  contDiff_const.mul ((b_C N 0).add (b_C N N))

lemma p_nn (h : 1 ≤ N) (v : ℝ) : 0 ≤ p N v :=
  mul_nonneg (pow_nonneg (pos h).le 5) (add_nonneg (b_nn _ _ _) (b_nn _ _ _))

lemma G_pos (v : ℝ) : 0 < G v := Real.exp_pos _
lemma G_le (v : ℝ) : G v ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg v))
lemma G_cont : Continuous G := by unfold G; fun_prop

lemma g_pos (h : 1 ≤ N) (v : ℝ) : 0 < g N v :=
  add_pos_of_nonneg_of_pos (p_nn h v)
    (mul_pos (one_div_pos.mpr (pow_pos (pos h) 3)) (G_pos v))

lemma g_cont (N : ℝ) : Continuous (g N) :=
  (p_C N).continuous.add (continuous_const.mul G_cont)

lemma g_le (h : 1 ≤ N) (v : ℝ) : g N v ≤ 3*N^5 := by
  have hN := pos h
  have hp : p N v ≤ N^5 * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [b_le N 0 v, b_le N N v]) (by positivity)
  have hq : 1/N^3 * G v ≤ 1 :=
    mul_le_one₀ ((div_le_iff₀ (by positivity : 0 < N^3)).mpr
      (by simpa using (one_le_pow₀ h : 1 ≤ N^3))) (G_pos v).le (G_le v)
  unfold g velocity
  linarith [one_le_pow₀ h (n := 5)]

lemma f_pos (h : 1 ≤ N) (t x v : ℝ) : 0 < f (g N) t x v :=
  mul_pos (G_pos _) (g_pos h v)

lemma f_le (h : 1 ≤ N) (t x v : ℝ) : f (g N) t x v ≤ g N v :=
  mul_le_of_le_one_left (g_pos h v).le (G_le _)

lemma f_cont (N t x : ℝ) : Continuous (f (g N) t x) :=
  (G_cont.comp (f := fun v : ℝ => x-t*v) (by fun_prop)).mul (g_cont N)

lemma f_floor (h : 1 ≤ N) (x v : ℝ) :
    (1 / N^3) * Real.exp (-(x^2) - v^2) ≤ f (g N) 0 x v := by
  rw [sub_eq_add_neg, Real.exp_add, f, zero_mul, sub_zero, g, velocity]
  change 1 / N^3 * (G x * G v) ≤ _
  rw [mul_add]
  nlinarith only [mul_nonneg (G_pos x).le (p_nn h v)]

/- A common integrable majorant for mass and second moments. -/
def D (v : ℝ) := (1 + v^2) * G v
def M := 81 + ∫ v, D v
def W (N v : ℝ) := 10*N^7 * (b N 0 v + b N N v) + (1/N) * D v

lemma D_nn (v : ℝ) : 0 ≤ D v := mul_nonneg (by positivity) (G_pos _).le

lemma D_int : Integrable D := by
  have h₁ : Integrable G := by
    unfold G
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have h₂ : Integrable (fun v : ℝ => v^2 * G v) := by
    simpa only [G, neg_mul, one_mul, Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
        (s := ((2:ℕ):ℝ)) (by norm_num)
  unfold D
  simpa [add_mul] using (h₁.add h₂ : Integrable (fun v => G v + v^2 * G v))

lemma M_pos : 0 < M :=
  add_pos_of_pos_of_nonneg (by norm_num) (integral_nonneg D_nn)

lemma W_int (h : 1 ≤ N) : Integrable (W N) :=
  (((b_int h 0).add (b_int h N)).const_mul (10*N^7)).add (D_int.const_mul _)

lemma W_mass (h : 1 ≤ N) : (∫ v, W N v) ≤ M/N := by
  have hN := pos h
  unfold W
  have hi : Integrable (fun v => 10*N^7 * (b N 0 v + b N N v)) :=
    ((b_int h 0).add (b_int h N)).const_mul _
  rw [integral_add hi (D_int.const_mul (1/N)), integral_const_mul, integral_add (b_int h _) (b_int h _),
    integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (b_mass h 0) (b_mass h N)) (by positivity : 0 ≤ 10*N^7)) le_rfl).trans ?_
  rw [M, le_div_iff₀ hN]
  field_simp
  linarith

lemma packet_bound (h : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ N) (v : ℝ) :
    (N^2 + v^2) * (N^5 * b N a v) ≤ 10*N^7 * b N a v := by
  have hN := pos h
  by_cases hv : v ∈ J N a
  · have hw : 2/N^8 ≤ 2 :=
      (div_le_iff₀ (by positivity : 0 < N^8)).mpr (by linarith [one_le_pow₀ h (n := 8)])
    have hv' : v^2 ≤ (3*N)^2 :=
      sq_le_sq' (by linarith [hv.1]) (by linarith [hv.2])
    calc
      _ ≤ (10*N^2) * (N^5 * b N a v) := mul_le_mul_of_nonneg_right
        (by nlinarith) (mul_nonneg (by positivity) (b_nn _ _ _))
      _ = _ := by ring
  · rw [b_out h a v hv]; simp

lemma W_bound (h : 1 ≤ N) (v : ℝ) : (N^2 + v^2) * g N v ≤ W N v := by
  have hN := pos h
  have h₁ := packet_bound h le_rfl hN.le v
  have h₂ := packet_bound h hN.le le_rfl v
  have h₃ : (N^2 + v^2) * (1/N^3 * G v) ≤ 1/N * D v := by
    unfold D
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr
      (one_le_pow₀ h (n := 2))) (sq_nonneg v)) (G_pos v).le]
  unfold g velocity p W
  linarith only [h₁, h₂, h₃]

lemma g_bound (h : 1 ≤ N) (v : ℝ) : g N v ≤ W N v :=
  (le_mul_of_one_le_left (g_pos h v).le
    (by nlinarith [one_le_pow₀ h (n := 2)] : 1 ≤ N^2 + v^2)).trans (W_bound h v)

lemma g_int (h : 1 ≤ N) : Integrable (g N) :=
  (W_int h).mono' (g_cont N).aestronglyMeasurable (ae_of_all _ fun v => by
    rw [Real.norm_eq_abs, abs_of_pos (g_pos h v)]; exact g_bound h v)

lemma ρ_bounds (h : 1 ≤ N) (t x : ℝ) : 0 ≤ ρ (g N) t x ∧ ρ (g N) t x ≤ M := by
  have hN := pos h
  refine ⟨integral_nonneg fun v => (f_pos h t x v).le, ?_⟩
  have hb : f (g N) t x ≤ W N := fun v => (f_le h t x v).trans (g_bound h v)
  have hi : Integrable (f (g N) t x) := (W_int h).mono'
    (f_cont N t x).aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_of_pos (f_pos h t x v)]; exact hb v)
  exact (integral_mono hi (W_int h) hb).trans ((W_mass h).trans
    (div_le_self M_pos.le h))

lemma log_bound (h : 1 ≤ N) (x v : ℝ) :
    |Real.log (f (g N) 0 x v)| ≤ 8*N^2 + x^2 + v^2 := by
  have hN := pos h
  have he := Real.log_le_sub_one_of_pos hN
  have hp : 0 < (1/N^3) * Real.exp (-(x^2) - v^2) := by positivity
  have hlo := Real.log_le_log hp (f_floor h x v)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div one_ne_zero
    (by positivity), Real.log_pow, Real.log_one, Real.log_exp] at hlo
  have hhi := Real.log_le_log (f_pos h 0 x v) ((f_le h 0 x v).trans (g_le h v))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hhi
  norm_num only [Nat.cast_ofNat] at hlo hhi
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma weight_bound (h : 1 ≤ N) (z : ℝ × ℝ) :
    ‖weight (g N) z‖ ≤ 10 * (D z.1 * W N z.2) := by
  rcases z with ⟨x, v⟩
  simp only [weight, Real.norm_eq_abs]
  have hn := one_le_pow₀ h (n := 2)
  have h₁ : 1 + x^2 + v^2 + |Real.log (f (g N) 0 x v)| ≤
      10 * (1 + x^2) * (N^2 + v^2) := by
    nlinarith only [log_bound h x v, hn, sq_nonneg v, sq_nonneg x,
      mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg x), mul_nonneg (sq_nonneg x) (sq_nonneg v)]
  rw [abs_of_nonneg (mul_nonneg (f_pos h 0 x v).le (by positivity))]
  refine (mul_le_mul_of_nonneg_left h₁ (f_pos h 0 x v).le).trans ?_
  calc
    _ = 10 * (D x * ((N^2 + v^2) * g N v)) := by simp only [f, zero_mul, sub_zero, D]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (W_bound h v) (D_nn x)) (by norm_num)

lemma weight_est (h : 1 ≤ N) : Integrable (weight (g N)) ∧
    (∫ z, weight (g N) z) ≤ 10*M^2 / N := by
  have hN := pos h
  have hc : Continuous (fun z : ℝ × ℝ => f (g N) 0 z.1 z.2) := by
    simp only [f, zero_mul, sub_zero]
    exact (G_cont.comp continuous_fst).mul ((g_cont N).comp continuous_snd)
  have hw : Continuous (weight (g N)) := by
    unfold weight
    exact hc.mul ((by fun_prop : Continuous (fun z : ℝ × ℝ => 1 + z.1^2 + z.2^2)).add
      (hc.log (fun z => (f_pos h _ _ _).ne')).abs)
  have hh : Integrable (fun z : ℝ × ℝ => 10 * (D z.1 * W N z.2)) := by
    rw [Measure.volume_eq_prod]
    exact (D_int.mul_prod (W_int h)).const_mul _
  have hi := hh.mono' hw.aestronglyMeasurable (ae_of_all _ (weight_bound h))
  refine ⟨hi, (integral_mono hi hh (fun z => (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans (weight_bound h z)))).trans ?_⟩
  rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul]
  have hu : (∫ x, D x) ≤ M := by unfold M; linarith
  have hm := M_pos
  calc
    _ ≤ 10 * (M * (M/N)) := by
      have hw0 : 0 ≤ ∫ x, W N x :=
        integral_nonneg (fun v => (g_pos h v).le.trans (g_bound h v))
      gcongr
      exact W_mass h
    _ = _ := by ring

lemma data_ok (h : 1 ≤ N) : admissible N (10*M^2) (A N) (p N) := by
  have ha : HasCompactSupport (A N) :=
    ((b_cpt h N).add (b_cpt h (-N))).mul_left (f := fun _ => N^8)
  have hp : HasCompactSupport (p N) :=
    ((b_cpt h 0).add (b_cpt h N)).mul_left (f := fun _ => N^5)
  exact ⟨A_C N, ha, fun v => ⟨A_nn N v, A_even N v⟩, A_gap h, A_le N, A_mass h,
    p_C N, hp, p_nn h, f_floor h, weight_est h⟩

lemma dynamics (N : ℝ) : solves N (A N) (g N) := by
  intro t x v
  have he : gain (A N) (g N) t x v = loss (A N) (g N) t x v := by
    simp only [gain, loss, rate, ← mul_assoc, integral_mul_const]
    rw [mul_comm]
  refine ⟨he, ?_⟩
  have hf : (fun s => f (g N) s (x + (s-t)*v) v) = fun _ => f (g N) t x v := by
    ext s
    simp only [f, show x + (s-t)*v - s*v = x - t*v by ring]
  rw [hf, he, sub_self, zero_div]
  exact hasDerivAt_const _ _

/- Collision frequency and loss are genuine integrals. -/
lemma integrand_int (h : 1 ≤ N) (t x v : ℝ) :
    Integrable (fun w => A N (v-w) * f (g N) t x w) := by
  have hc : Continuous (fun w => A N (v-w) * f (g N) t x w) :=
    ((A_C N).continuous.comp (continuous_const.sub continuous_id')).mul (f_cont N t x)
  apply ((g_int h).const_mul (2*N^8)).mono' hc.aestronglyMeasurable
  refine ae_of_all _ fun w => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (A_nn _ _) (f_pos h _ _ _).le)]
  exact mul_le_mul (A_le _ _) (f_le h _ _ _) (f_pos h _ _ _).le (by positivity)

lemma rate_nn (h : 1 ≤ N) (t x v : ℝ) : 0 ≤ rate (A N) (g N) t x v :=
  integral_nonneg (fun w => mul_nonneg (A_nn _ _) (f_pos h t x w).le)

lemma loss_nn (h : 1 ≤ N) (t x v : ℝ) : 0 ≤ loss (A N) (g N) t x v :=
  mul_nonneg (f_pos h t x v).le (rate_nn h t x v)

lemma loss_int (h : 1 ≤ N) (t x : ℝ) : Integrable (loss (A N) (g N) t x) := by
  have hc : Continuous (fun z : ℝ × ℝ => A N (z.1-z.2) * f (g N) t x z.2) :=
    ((A_C N).continuous.comp (continuous_fst.sub continuous_snd)).mul
      ((f_cont N t x).comp continuous_snd)
  have hr : StronglyMeasurable (rate (A N) (g N) t x) :=
    hc.stronglyMeasurable.integral_prod_right'
  have hl : StronglyMeasurable (loss (A N) (g N) t x) :=
    (f_cont N t x).stronglyMeasurable.mul hr
  apply ((g_int h).const_mul (2*N^8 * (∫ w, g N w))).mono' hl.aestronglyMeasurable
  refine ae_of_all _ fun v => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (loss_nn h t x v), loss, mul_comm _ (g N v)]
  refine mul_le_mul (f_le h t x v) ?_ (rate_nn h t x v) (g_pos h v).le
  rw [← integral_const_mul]
  exact integral_mono (integrand_int h t x v) ((g_int h).const_mul (2*N^8))
    (fun w => mul_le_mul (A_le _ _) (f_le h _ _ _) (f_pos h _ _ _).le (by positivity))

/- Lower bounds on the overlap of the two beams. -/
def d := Real.exp (-4)
def c := d / (1 + M)
lemma d_pos : 0 < d := Real.exp_pos _
lemma c_pos : 0 < c := div_pos d_pos (add_pos one_pos M_pos)

variable {t x v w : ℝ}

lemma overlap (h : 1 ≤ N) (ht : t ∈ Ioo (0:ℝ) (1/N)) (hx : x ∈ Icc (0:ℝ) 1)
    (hv : 0 ≤ v) (hv' : v ≤ N + 1) : d ≤ G (x - t*v) := by
  have hN := pos h
  have hu : t*v ≤ 2 := calc
    _ ≤ 1/N * (N+1) := mul_le_mul ht.2.le hv' hv (by positivity)
    _ ≤ 2 := by field_simp; linarith
  apply Real.exp_le_exp.mpr
  have hq : (x - t*v)^2 ≤ (2:ℝ)^2 :=
    sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2, mul_nonneg ht.1.le hv])
  linarith

lemma slow (h : 1 ≤ N) (ht : t ∈ Ioo (0:ℝ) (1/N)) (hx : x ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) (1/N^8)) : d*N^5 ≤ f (g N) t x v := by
  have hN := pos h
  have he : b N 0 v = 1 := b_one h (by rw [sub_zero, abs_of_nonneg hv.1]; exact hv.2)
  refine mul_le_mul (overlap h ht hx hv.1 (by linarith [width h, hv.2])) ?_
    (by positivity) (G_pos _).le
  unfold g velocity p
  rw [he]
  nlinarith only [mul_nonneg (by positivity : 0 ≤ N^5) (b_nn N N v),
    mul_nonneg (by positivity : 0 ≤ 1/N^3) (G_pos v).le]

lemma fast (h : 1 ≤ N) (ht : t ∈ Ioo (0:ℝ) (1/N)) (hx : x ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc N (N + 1/N^8)) : d*N^5 ≤ f (g N) t x w := by
  have hN := pos h
  have he : b N N w = 1 :=
    b_one h (by rw [abs_of_nonneg (sub_nonneg.mpr hw.1)]; linarith [hw.2])
  refine mul_le_mul (overlap h ht hx (hN.le.trans hw.1) (by linarith [width h, hw.2])) ?_
    (by positivity) (G_pos _).le
  unfold g velocity p
  rw [he]
  nlinarith only [mul_nonneg (by positivity : 0 ≤ N^5) (b_nn N 0 w),
    mul_nonneg (by positivity : 0 ≤ 1/N^3) (G_pos w).le]

lemma peak (h : 1 ≤ N) (hv : v ∈ Icc (0:ℝ) (1/N^8))
    (hw : w ∈ Icc N (N + 1/N^8)) : N^8 ≤ A N (v-w) := by
  have he : b N (-N) (v-w) = 1 :=
    b_one h (abs_le.mpr ⟨by linarith [hv.1, hw.2], by linarith [hv.2, hw.1]⟩)
  rw [A, he]
  exact le_mul_of_one_le_right (by positivity) (by linarith [b_nn N N (v-w)])

lemma rate_lower (h : 1 ≤ N) (ht : t ∈ Ioo (0:ℝ) (1/N)) (hx : x ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) (1/N^8)) : d*N^5 ≤ rate (A N) (g N) t x v := by
  have hN := pos h
  have hd := d_pos
  refine le_trans ?_ (setIntegral_le_integral (s := Icc N (N + 1/N^8))
    (integrand_int h t x v) (ae_of_all _ fun w => mul_nonneg (A_nn _ _) (f_pos h _ _ _).le))
  refine le_trans ?_ (setIntegral_mono_on (f := fun _ => N^8 * (d*N^5))
    continuous_const.integrableOn_Icc (integrand_int h t x v).integrableOn
    measurableSet_Icc (fun w hw => mul_le_mul (peak h hv hw) (fast h ht hx hw)
      (by positivity) (A_nn _ _)))
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, add_sub_cancel_left,
    max_eq_left (by positivity)]
  apply le_of_eq
  field_simp

lemma multiplier_lower (h : 1 ≤ N) (ht : t ∈ Ioo (0:ℝ) (1/N)) (hx : x ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) (1/N^8)) :
    c*N^5 ≤ rate (A N) (g N) t x v / (1 + ρ (g N) t x) := by
  have hb := ρ_bounds h t x
  rw [c, div_mul_eq_mul_div]
  exact div_le_div₀ (rate_nn h _ _ _) (rate_lower h ht hx hv)
    (add_pos_of_pos_of_nonneg one_pos hb.1) (by linarith [hb.2])

lemma loss_lower (h : 1 ≤ N) (ht : t ∈ Ioo (0:ℝ) (1/N)) (hx : x ∈ Icc (0:ℝ) 1) :
    d^2 * N^2 ≤ ∫ v in Icc (0:ℝ) 1, loss (A N) (g N) t x v := by
  have hN := pos h
  have hd := d_pos
  refine le_trans ?_ (integral_mono_measure
    (Measure.restrict_mono (Icc_subset_Icc le_rfl (width h)) le_rfl)
    (ae_of_all _ (loss_nn h t x)) (loss_int h t x).integrableOn)
  refine le_trans ?_ (setIntegral_mono_on (f := fun _ => (d*N^5)*(d*N^5))
    continuous_const.integrableOn_Icc (loss_int h t x).integrableOn
    measurableSet_Icc (fun v hv => mul_le_mul (slow h ht hx hv) (rate_lower h ht hx hv)
      (by positivity) (f_pos h _ _ _).le))
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero,
    max_eq_left (by positivity)]
  apply le_of_eq
  field_simp

lemma tested_lower (h : 1 ≤ N) (ht : t ∈ Ioo (0:ℝ) (1/N)) (hx : x ∈ Icc (0:ℝ) 1) :
    c^2 * N^2 ≤ tested N (A N) (g N) (t,x) := by
  have hN := pos h
  obtain ⟨hρ, hρ'⟩ := ρ_bounds h t x
  have hp := M_pos
  have hδ : 1/N * ρ (g N) t x ≤ M :=
    (mul_le_of_le_one_left hρ (div_le_self (by norm_num) h)).trans hρ'
  have hi := loss_lower h ht hx
  rw [c, div_pow, div_mul_eq_mul_div, sq (1 + M)]
  exact div_le_div₀ ((by positivity : 0 ≤ d^2 * N^2).trans hi) hi (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

lemma divergence (h : 1 ≤ N) :
    ENNReal.ofReal (c^2 * N) ≤
      ∫⁻ z in (Ioo (0:ℝ) 1 ×ˢ (univ : Set ℝ)), ENNReal.ofReal |tested N (A N) (g N) z| := by
  have hN := pos h
  let S := Ioo (0:ℝ) (1/N) ×ˢ Icc (0:ℝ) 1
  have hs : S ⊆ Ioo (0:ℝ) 1 ×ˢ (univ : Set ℝ) :=
    prod_mono (Ioo_subset_Ioo le_rfl (div_le_self (by norm_num) h)) (subset_univ _)
  refine le_trans ?_ (lintegral_mono_set hs)
  refine le_trans ?_ (lintegral_mono_ae (f := fun _ => ENNReal.ofReal (c^2 * N^2)) ?_)
  · rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Icc, sub_zero, sub_zero, ENNReal.ofReal_one, mul_one,
      ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    field_simp
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with z hz
    exact ENNReal.ofReal_le_ofReal ((tested_lower h hz.1 hz.2).trans (le_abs_self _))

end
end BeamExample

open BeamExample in
theorem OMA.solution : type_of% @OMA.S_mo_172318.main := by
  have hm := M_pos
  refine ⟨c, 10*M^2, c_pos, by positivity, fun N h =>
    ⟨A N, p N, data_ok h, dynamics N, ?_, divergence h⟩⟩
  exact fun _ ht _ hx _ hv => multiplier_lower h ht hx hv
