import OMAStatements.S_mo_75052

open OMA.S_mo_75052 Filter Topology Real

namespace OMA.Mo75052

lemma log_two : 0 < log 2 := log_pos (by norm_num)

section Reading

variable {ι : Type*} [Fintype ι] [Nonempty ι] {d : ι → ℕ → ℝ}

lemma trace_sum (hd : ∀ i k, 0 < d i k) (k : ℕ) :
    log 2 * curve d k = (∑ i, (log (d i k) - log (d i 0))) / (Fintype.card ι : ℝ) := by
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hl := log_two
  unfold curve
  simp only [if_pos (hd _ _)]
  field_simp

lemma geometric (hd : ∀ i k, 0 < d i k) (k : ℕ) :
    (∏ i, d i k / d i 0) = exp (Fintype.card ι * (curve d k * log 2)) := by
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mul_comm (curve d k), trace_sum hd, mul_div_cancel₀ _ hc.ne', exp_sum]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Real.exp_sub, exp_log (hd i k), exp_log (hd i 0)]

lemma thousand (hd : ∀ i k, 0 < d i k) (k : ℕ) (hk : curve d k = 10) :
    (∏ i, d i k / d i 0) = 1024 ^ Fintype.card ι := by
  rw [geometric hd, hk, exp_nat_mul,
    show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log (by norm_num : 0 < (2 : ℝ))]
  norm_num

lemma deviation (hd : ∀ i k, 0 < d i k) (a b : ℕ) (h c : ℝ) (hab : a < b)
    (hh : 0 < h) (ε : ℝ)
    (he : ∀ i, |log (d i b) - log (d i a) - c * ((b-a : ℕ) * h)| ≤ ε) :
    |estimate d a b h - c| ≤ ε / ((b-a : ℕ) * h) := by
  let t := ((b-a : ℕ) : ℝ) * h
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)) hh
  let e : ι → ℝ := fun i => log (d i b) - log (d i a) - c*t
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs : |∑ i, e i| ≤ Fintype.card ι * ε := by
    calc
      _ ≤ ∑ i, |e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, ε := Finset.sum_le_sum fun i _ => he i
      _ = _ := by simp
  have hid : estimate d a b h - c = (∑ i, e i) / (Fintype.card ι : ℝ) / t := by
    unfold estimate
    rw [mul_sub, trace_sum hd, trace_sum hd]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change ((_ / _ - _ / _) / t - c) = _
    field_simp
    ring
  rw [hid, abs_div, abs_div, abs_of_pos ht, abs_of_pos hc]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hc).mpr (by rwa [mul_comm ε])) ht.le

lemma exact_window (hd : ∀ i k, 0 < d i k) (a b : ℕ) (h c : ℝ) (hab : a < b)
    (hh : 0 < h) (he : ∀ i, d i b = d i a * exp (c * ((b-a : ℕ) * h))) :
    estimate d a b h = c := by
  have hz := deviation hd a b h c hab hh 0 (fun i => by
    rw [he i, log_mul (hd i a).ne' (exp_pos _).ne', log_exp]
    ring_nf
    simp)
  rw [zero_div, abs_nonpos_iff, sub_eq_zero] at hz
  exact hz

omit [Nonempty ι] in
lemma bounded (d : ι → ℕ → ℝ) (h M : ℝ) (hh : 0 < h) (hm : ∀ k, |curve d k| ≤ M) :
    Tendsto (fun k : ℕ => estimate d 0 k h) atTop (𝓝 0) := by
  have ht (c : ℝ) : Tendsto (fun k : ℕ => c / (k*h)) atTop (𝓝 0) := by
    have hw : Tendsto (fun k : ℕ => (c / h) / k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact hw.congr' (Eventually.of_forall fun k => by dsimp only; ring)
  have hz : curve d 0 = 0 := by simp [curve]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (ht (log 2 * -M)) (ht (log 2 * M)) ?_ ?_
  · intro k
    dsimp only
    rw [estimate, hz, sub_zero, Nat.sub_zero]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_le.mp (hm k)).1 log_two.le) (by positivity)
  · intro k
    dsimp only
    rw [estimate, hz, sub_zero, Nat.sub_zero]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_le.mp (hm k)).2 log_two.le) (by positivity)

end Reading

section Directions

variable {κ : Type*} [Fintype κ]

lemma distance_lower (r x : κ → ℝ) (j : κ) (k : ℕ) :
    |x j| * exp ((k : ℝ) * r j) ≤ distance r x k := by
  have hs := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => (x i * exp ((k : ℝ)*r i))^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hw := Real.sqrt_le_sqrt hs
  rw [sqrt_sq_eq_abs, abs_mul, abs_of_pos (exp_pos _)] at hw
  exact hw

lemma distance_pos (r x : κ → ℝ) (j : κ) (h : x j ≠ 0) (k : ℕ) : 0 < distance r x k :=
  lt_of_lt_of_le (mul_pos (abs_pos.mpr h) (exp_pos _)) (distance_lower r x j k)

lemma distance_upper (r x : κ → ℝ) (j : κ) (hr : ∀ i, x i ≠ 0 → r i ≤ r j) (k : ℕ) :
    distance r x k ≤ distance r x 0 * exp ((k : ℝ) * r j) := by
  calc
    _ ≤ sqrt (∑ i, (x i * exp ((k : ℝ) * r j))^2) := by
      unfold distance
      refine sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
      by_cases hx : x i = 0
      · simp [hx]
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hr i hx) (Nat.cast_nonneg _))) 2) (sq_nonneg _)
    _ = _ := by
      simp only [mul_pow, ← Finset.sum_mul, distance, Nat.cast_zero, zero_mul, exp_zero, mul_one]
      rw [sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), sqrt_sq (exp_pos _).le]

lemma direction (r x : κ → ℝ) (j : κ) (hx : x j ≠ 0) (hr : ∀ i, x i ≠ 0 → r i ≤ r j) :
    Growth r x (r j) := by
  have hz := distance_pos r x j hx 0
  let c := log |x j| - log (distance r x 0)
  have hlim : Tendsto (fun k : ℕ => c / k + r j) atTop (𝓝 (r j)) := by
    have hw : Tendsto (fun k : ℕ => c / k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using hw.add_const (r j)
  unfold Growth
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have h := log_le_log (mul_pos (abs_pos.mpr hx) (exp_pos _)) (distance_lower r x j k)
    rw [log_mul (abs_pos.mpr hx).ne' (exp_pos _).ne', log_exp] at h
    rw [le_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    dsimp [c]
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have h := log_le_log (distance_pos r x j hx k) (distance_upper r x j hr k)
    rw [log_mul hz.ne' (exp_pos _).ne', log_exp] at h
    rw [div_le_iff₀ hp]
    linarith

end Directions

lemma averaged {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (r : κ → ℝ) (v : ι → κ → ℝ) (j : κ) (hr : ∀ i, r i ≤ r j) (hv : ∀ s, v s j ≠ 0) :
    Tendsto (fun k : ℕ => log 2 * curve (fun s => distance r (v s)) k / k)
      atTop (𝓝 (r j)) := by
  have hd : ∀ s k, 0 < distance r (v s) k := fun s => distance_pos r _ j (hv s)
  have hc : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hs := tendsto_finsetSum (s := Finset.univ) (x := atTop) (a := fun _ : ι => r j)
    (f := fun s k => (log (distance r (v s) k) - log (distance r (v s) 0)) / (k : ℝ))
    (fun s _ => direction r (v s) j (hv s) (fun i _ => hr i))
  have hm := hs.div_const (Fintype.card ι : ℝ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc] at hm
  refine hm.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [trace_sum hd]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring

lemma axial (r : Fin 3 → ℝ) (j : Fin 3) : Growth r (axis j) (r j) := by
  refine direction r _ j (by simp [axis]) ?_
  intro i hi
  have h : i = j := by
    by_contra hne
    exact hi (by simp [axis, hne])
  exact le_of_eq (congrArg r h)

lemma sample_dist (b : ℝ) (k : ℕ) :
    distance (model b) (axis 0) k = exp (k * log 2) := by
  rw [distance, Fin.sum_univ_three]
  simp [axis, model, Real.sqrt_sq (exp_pos _).le]

lemma sample_plot (b : ℝ) (k : ℕ) :
    curve (fun _ : Unit => distance (model b) (axis 0)) k = k := by
  have hl := log_two
  simp [curve, sample_dist, Real.exp_pos, hl.ne']

end OMA.Mo75052

open OMA.Mo75052

theorem OMA.solution : type_of% @OMA.S_mo_75052.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _ _ d hd
    exact ⟨by simp [curve], geometric hd, thousand hd, bounded d, fun a b h c hab hh =>
      ⟨exact_window hd a b h c hab hh, deviation hd a b h c hab hh⟩⟩
  · intro κ _ r x j
    exact direction r x j
  · intro ι κ _ _ _ r v j
    exact averaged r v j
  · intro b _
    exact ⟨log_two, axial _ 0, axial _ 1, axial _ 2, sample_plot b⟩
