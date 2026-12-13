import OMAStatements.S_mo_289489

-- Credit: @yuanli19960805
-- The exponential residual also appears in @davidNbreslauer's LTS note 843778.
-- We use separated subsets of grids to count isolated roots, including singular roots.

open Filter

namespace OMA.S_mo_289489

variable {n : ℕ}

private lemma step_pos (k : ℕ) : 0 < step k :=
  one_div_pos.mpr (by exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)

private lemma step_small {e : ℝ} (he : 0 < e) :
    ∀ᶠ k : ℕ in atTop, step k < e :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds he)

private lemma grid_mem_cube {m : ℕ} {x : Fin n → ℝ} (hx : x ∈ grid n m) :
    x ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
  have hp : (0 : ℝ) < m + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  constructor
  · intro i
    exact div_nonneg (Nat.cast_nonneg _) hp.le
  · intro i
    apply (div_le_iff₀ hp).2
    change ((a i).val : ℝ) ≤ 1 * ((m : ℝ) + 1)
    rw [one_mul]
    exact_mod_cast Nat.le_of_lt_succ (a i).isLt

private lemma close_grid (m : ℕ) {x : Fin n → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    ∃ y ∈ grid n m, dist x y < step m := by
  have hp : (0 : ℝ) < m + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have hb (i : Fin n) : ⌊x i * ((m : ℝ) + 1)⌋₊ ≤ m + 1 := by
    have hi : x i ≤ 1 := hx.2 i
    have hle : x i * ((m : ℝ) + 1) ≤ ((m+1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact mul_le_of_le_one_left hp.le hi
    exact (Nat.floor_mono hle).trans_eq (Nat.floor_natCast _)
  let a : Fin n → Fin (m+2) :=
    fun i => ⟨⌊x i * ((m : ℝ) + 1)⌋₊, Nat.lt_succ_of_le (hb i)⟩
  refine ⟨_, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, ?_⟩
  apply (dist_pi_lt_iff (step_pos m)).2
  intro i
  have hle : ((a i).val : ℝ) ≤ x i * ((m : ℝ) + 1) :=
    Nat.floor_le (mul_nonneg (hx.1 i) hp.le)
  have hlt : x i * ((m : ℝ) + 1) < (a i).val + 1 :=
    Nat.lt_floor_add_one _
  change dist (x i) ((a i).val / ((m : ℝ) + 1)) < 1 / ((m : ℝ) + 1)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr hle)),
    lt_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  linarith

private def roots (F : (Fin n → ℝ) → (Fin n → ℝ)) :=
  Set.Icc (0 : Fin n → ℝ) 1 ∩ {x | F x = 0}

private lemma roots_compact {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : Continuous F) : IsCompact (roots F) :=
  isCompact_Icc.inter_right (isClosed_eq hF continuous_const)

private lemma approximate {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : Continuous F)
    (t : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ roots F, ∃ y ∈ sample F t m, dist x y < e := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (0 : Fin n → ℝ) 1) hF.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp huc _ (step_pos t)
  filter_upwards [step_small hδ, step_small he] with m hm hme x hx
  obtain ⟨y, hy, hxy⟩ := close_grid m hx.1
  refine ⟨y, Finset.mem_filter.mpr ⟨hy, ?_⟩, hxy.trans hme⟩
  have hbound := h x hx.1 y (grid_mem_cube hy) (hxy.trans hm)
  rw [show F x = 0 from hx.2, dist_comm] at hbound
  exact hbound

private lemma sound {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : Continuous F)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, ∀ x ∈ sample F t m, ∃ y ∈ roots F, dist x y < e := by
  let far : Set (Fin n → ℝ) :=
    Set.Icc 0 1 ∩ (⋂ y ∈ roots F, {x | e ≤ dist x y})
  have hfar : IsCompact far :=
    isCompact_Icc.inter_right (isClosed_biInter fun y _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have nex (x : Fin n → ℝ) (h : x ∈ Set.Icc (0 : Fin n → ℝ) 1)
      (h' : ¬ ∃ y ∈ roots F, dist x y < e) : x ∈ far := by
    refine ⟨h, Set.mem_iInter₂.mpr fun y hy => ?_⟩
    exact le_of_not_gt (fun hxy => h' ⟨y, hy, hxy⟩)
  by_cases hn : far.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hfar.exists_isMinOn hn
      (hF.dist (continuous_const (y := (0 : Fin n → ℝ)))).continuousOn
    have hzpos : 0 < dist (F z) 0 := by
      apply dist_pos.mpr
      intro hzero
      have hbad : e ≤ dist z z := Set.mem_iInter₂.mp hz.2 z ⟨hz.1, hzero⟩
      simp [not_le.mpr he] at hbad
    filter_upwards [step_small hzpos] with t ht m x hx
    obtain ⟨hg, hsm⟩ := Finset.mem_filter.mp hx
    by_contra hb
    exact (not_le.mpr (hsm.trans ht)) (hmin (nex x (grid_mem_cube hg) hb))
  · exact Eventually.of_forall fun _ _ x hx => by
      by_contra hb
      exact hn ⟨x, nex x (grid_mem_cube (Finset.mem_filter.mp hx).1) hb⟩

private lemma upper_packing {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : Continuous F) (hfin : (roots F).Finite) (k : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, packing k (sample F t m) ≤ (roots F).ncard := by
  classical
  filter_upwards [sound hF (half_pos (step_pos k))] with t ht m
  rw [Set.ncard_eq_toFinset_card (roots F) hfin]
  apply Finset.sup_le
  intro a ha
  obtain ⟨hsub, hsep⟩ := Finset.mem_filter.mp ha
  have hnear (x) (hx : x ∈ a) : ∃ y ∈ roots F, dist x y < step k / 2 :=
    ht m x (Finset.mem_powerset.mp hsub hx)
  choose! f hf hd using hnear
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    exact hfin.mem_toFinset.mpr (hf x hx)
  · intro x hx y hy hxy
    by_contra hne
    have h₁ := hd x hx
    rw [hxy] at h₁
    have h₂ := hd y hy
    rw [dist_comm] at h₂
    have h₃ := dist_triangle x (f y) y
    exact (not_lt_of_ge (show dist x y ≤ step k by linarith)) (hsep x hx y hy hne)

private lemma lower_packing {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : Continuous F) (s : Finset (Fin n → ℝ)) (hsub : (s : Set (Fin n → ℝ)) ⊆ roots F) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, ∀ᶠ m : ℕ in atTop,
      s.card ≤ packing k (sample F t m) := by
  classical
  have hsep : ∀ᶠ k : ℕ in atTop, ∀ x ∈ (s : Set (Fin n → ℝ)), ∀ y ∈ (s : Set (Fin n → ℝ)),
      x ≠ y → 3 * step k < dist x y := by
    refine (eventually_all_finite s.finite_toSet).mpr fun x hx => ?_
    refine (eventually_all_finite s.finite_toSet).mpr fun y hy => ?_
    by_cases h : x = y
    · exact Eventually.of_forall fun k h' => (h' h).elim
    filter_upwards [step_small (div_pos (dist_pos.mpr h) (show (0:ℝ) < 3 by norm_num))]
      with k hk hne
    linarith
  filter_upwards [hsep] with k hk t
  filter_upwards [approximate hF t (step_pos k)] with m hm
  have hnear (x) (hx : x ∈ s) : ∃ y ∈ sample F t m, dist x y < step k :=
    hm x (hsub hx)
  choose! f hf hd using hnear
  have far (x) (hx : x ∈ s) (y) (hy : y ∈ s) (h : x ≠ y) :
      step k < dist (f x) (f y) := by
    have h₁ := hd x hx
    have h₂ := hd y hy
    rw [dist_comm] at h₂
    have h₃ := hk x hx y hy h
    linarith [dist_triangle x (f x) y, dist_triangle (f x) (f y) y]
  have inj : Set.InjOn f (s : Set (Fin n → ℝ)) := by
    intro x hx y hy hxy
    by_contra hne
    have h := far x hx y hy hne
    rw [hxy, dist_self] at h
    exact (step_pos k).not_ge h.le
  rw [← Finset.card_image_iff.mpr inj]
  apply Finset.le_sup (f := Finset.card)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hf x hx
  · intro z hz w hw hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    exact far x hx y hy (fun h => hne (congrArg f h))

private lemma bounds_iff {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : Continuous F) (b : ℕ) :
    boundedSamples F b ↔ (roots F).Finite ∧ (roots F).ncard ≤ b := by
  constructor
  · intro h
    have hsub (A : Set (Fin n → ℝ)) (ha : A ⊆ roots F) (hf : A.Finite) :
        A.ncard ≤ b := by
      rw [Set.ncard_eq_toFinset_card A hf]
      obtain ⟨k, hk⟩ := (lower_packing hF hf.toFinset (by simpa using ha)).exists
      obtain ⟨t, ht⟩ := (h k).exists
      obtain ⟨m, hl, hu⟩ := ((hk t).and ht).exists
      exact hl.trans hu
    have hf : (roots F).Finite := by
      by_contra hI
      obtain ⟨A, ha, hf, he⟩ := Set.Infinite.exists_subset_ncard_eq hI (b + 1)
      exact (Nat.not_succ_le_self b) (he.ge.trans (hsub A ha hf))
    exact ⟨hf, hsub _ (Set.Subset.refl _) hf⟩
  · rintro ⟨hf, hb⟩ k
    filter_upwards [upper_packing hF hf k] with t ht
    exact Eventually.of_forall fun m => (ht m).trans hb

private lemma count_eq {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : Continuous F) (hd : IsDiscrete (roots F)) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ t : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      packing k (sample F t m) = (roots F).ncard := by
  have hf := (roots_compact hF).finite hd
  filter_upwards [lower_packing hF hf.toFinset (by simp)] with k hk
  filter_upwards [upper_packing hF hf k] with t ht
  filter_upwards [hk t] with m hm
  exact le_antisymm (ht m) (by rwa [Set.ncard_eq_toFinset_card _ hf])

private lemma exp_cont : Continuous Real.exp := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr ?_
  intro e he
  have hx := Real.exp_pos x
  have h2 : 0 < Real.exp x * 2 := mul_pos hx (by norm_num)
  refine ⟨min 1 (e / (Real.exp x * 2)), lt_min one_pos (div_pos he h2), ?_⟩
  intro y hy
  rw [Real.dist_eq, lt_min_iff] at hy
  rw [Real.dist_eq]
  have hb : |Real.exp (y - x) - 1| ≤ |y - x| * 2 := by
    simpa using Real.exp_bound hy.1.le (n := 1) (by decide)
  have hid : Real.exp y - Real.exp x = Real.exp x * (Real.exp (y - x) - 1) := by
    rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
  rw [hid, abs_mul, abs_of_pos hx]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb hx.le) ?_
  convert (lt_div_iff₀ h2).mp hy.2 using 1
  ring

private lemma residual_cont (P : Fin n → MvPolynomial (Fin n) ℝ) :
    Continuous (residual P) := by
  apply continuous_pi
  intro i
  exact (continuous_apply i).sub ((continuous_const.sub
    (continuous_finsetSum Finset.univ fun j _ => continuous_apply j)).mul
      (exp_cont.comp (MvPolynomial.continuous_eval (P i)).neg))

private lemma solutions_eq (P : Fin n → MvPolynomial (Fin n) ℝ) :
    solutions P = roots (residual P) := by
  ext x
  constructor
  · rintro ⟨⟨hpos, hsum⟩, l, hl, hg⟩
    refine ⟨⟨fun i => (hpos i).le, fun i => ?_⟩, ?_⟩
    · exact le_trans (Finset.single_le_sum (f := x) (fun j _ => (hpos j).le)
        (Finset.mem_univ i)) hsum.le
    · change residual P x = 0
      ext i
      change x i - (1 - ∑ j, x j) * Real.exp (-(MvPolynomial.eval x (P i))) = 0
      have heq := hl i
      rw [← eq_neg_of_add_eq_zero_left heq, hg i, mul_div_cancel₀ _ (sub_pos.mpr hsum).ne',
        sub_self]
  · rintro ⟨hc, hz⟩
    have heq (i : Fin n) :
        x i = (1 - ∑ j, x j) * Real.exp (-(MvPolynomial.eval x (P i))) :=
      sub_eq_zero.mp (congrFun (show residual P x = 0 from hz) i)
    have hsum : ∑ j, x j < 1 := by
      by_contra! h
      have hn (i : Fin n) : x i ≤ 0 := (heq i).trans_le
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Real.exp_pos _).le)
      have hzero := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hn i)
      linarith
    have hs := sub_pos.mpr hsum
    have hp (i : Fin n) : 0 < x i := (heq i).symm ▸ mul_pos hs (Real.exp_pos _)
    refine ⟨⟨hp, hsum⟩, fun i => -MvPolynomial.eval x (P i), fun i => neg_add_cancel _, ?_⟩
    intro i
    exact (eq_div_iff hs.ne').mpr ((mul_comm _ _).trans (heq i).symm)

private lemma free_projection (P : Fin n → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : ∃ l, lifted P x l :=
  ⟨fun i => -MvPolynomial.eval x (P i), fun _ => neg_add_cancel _⟩

private lemma spurious (hn : 0 < n) (P : Fin n → MvPolynomial (Fin n) ℝ) :
    ∃ x, interiorPoint x ∧ (∃ l, lifted P x l) ∧ x ∉ solutions P := by
  let i : Fin n := ⟨0, hn⟩
  let f (x : Fin n → ℝ) := Real.exp (-MvPolynomial.eval x (P i))
  have hc : Continuous f := exp_cont.comp (MvPolynomial.continuous_eval (P i)).neg
  obtain ⟨z, _, hmin⟩ := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).exists_isMinOn
    ⟨0, le_rfl, fun _ => zero_le_one⟩ hc.continuousOn
  have hz : 0 < f z := Real.exp_pos _
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let a := min (f z / 4) (1 / ((n : ℝ) * 2))
  have ha : 0 < a := lt_min (div_pos hz (by norm_num))
    (div_pos one_pos (mul_pos hn' (by norm_num)))
  have ha₁ : a ≤ f z / 4 := min_le_left _ _
  have ha₂ : a * ((n : ℝ) * 2) ≤ 1 :=
    (le_div_iff₀ (mul_pos hn' (show (0:ℝ) < 2 by norm_num))).mp (min_le_right _ _)
  let x : Fin n → ℝ := fun _ => a
  have hsum : ∑ j, x j ≤ (1 : ℝ) / 2 := by
    simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  refine ⟨x, ⟨fun _ => ha, by linarith⟩, free_projection P x, ?_⟩
  rw [solutions_eq]
  intro hx
  have hx₁ : a = (1 - ∑ j, x j) * f x :=
    sub_eq_zero.mp (congrFun (show residual P x = 0 from hx.2) i)
  have hx₂ : f z ≤ f x := hmin hx.1
  have hx₃ := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - ∑ j, x j by linarith)
    hx₂ hz.le (by linarith)
  linarith

end OMA.S_mo_289489

open OMA.S_mo_289489

theorem OMA.solution : type_of% @OMA.S_mo_289489.main := by
  intro n P
  have hc := residual_cont P
  refine ⟨?_, ?_, free_projection P, fun hn => spurious hn P, ?_, ?_, ?_⟩
  · intro x
    rw [solutions_eq]
    rfl
  · intro ε he
    rw [solutions_eq]
    filter_upwards [sound hc he] with t ht
    filter_upwards [approximate hc t he] with m hm
    exact ⟨hm, ht m⟩
  · rw [solutions_eq]
    exact bounds_iff hc
  · rw [solutions_eq]
    constructor
    · intro hd
      exact ⟨_, (bounds_iff hc _).mpr ⟨(roots_compact hc).finite hd, le_rfl⟩⟩
    · rintro ⟨b, hb⟩
      exact ((bounds_iff hc b).mp hb).1.isDiscrete
  · rw [solutions_eq]
    intro hd
    exact ⟨⟨(bounds_iff hc _).mpr ⟨(roots_compact hc).finite hd, le_rfl⟩,
      fun b hb => ((bounds_iff hc b).mp hb).2⟩, count_eq hc hd⟩
