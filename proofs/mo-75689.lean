import OMAStatements.S_mo_75689

/-!
A decreasing sequence of closed initial intervals gives the precise quantile
inequality, including atoms. This same inequality guides every bisection step
and identifies the output law on the generating intervals.
-/

open MeasureTheory Set Filter Function
open scoped unitInterval ENNReal Topology
open OMA.S_mo_75689

namespace MO75689

private theorem quantile_le (ν : Measure I) [IsProbabilityMeasure ν] (u x : I) :
    quantile ν u ≤ x ↔ ENNReal.ofReal (u : ℝ) ≤ ν (Iic x) := by
  unfold quantile
  constructor
  · intro h
    by_cases hx : x = 1
    · have hone : Iic (1 : I) = univ := eq_univ_of_forall fun _ => unitInterval.le_one'
      rw [hx, hone, measure_univ, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (unitInterval.le_one u)
    obtain ⟨y, hy, hyx, hlim⟩ :=
      exists_seq_strictAnti_tendsto' (lt_of_le_of_ne unitInterval.le_one' hx)
    have hcap : Iic x = ⋂ n, Iic (y n) := by
      ext z
      simp only [mem_Iic, mem_iInter]
      exact ⟨fun hz n => hz.trans (hyx n).1.le,
        fun hz => ge_of_tendsto hlim (Eventually.of_forall hz)⟩
    have hanti : Antitone (fun n => Iic (y n)) :=
      fun _ _ hij => Iic_subset_Iic.mpr (hy.antitone hij)
    rw [hcap, hanti.measure_iInter (fun _ => measurableSet_Iic.nullMeasurableSet)
      ⟨0, measure_ne_top ν _⟩]
    refine le_iInf fun n => le_of_not_gt fun hbad => ?_
    exact (hyx n).1.not_ge (le_trans (le_sSup (show y n ∈
      {z : I | ν (Iic z) < ENNReal.ofReal (u : ℝ)} from hbad)) h)
  · intro hu
    refine sSup_le fun z hz => le_of_not_gt fun hx => ?_
    exact (not_lt_of_ge (hu.trans (measure_mono (Iic_subset_Iic.mpr hx.le)))) hz

private theorem bisect (ν : Measure I) [IsProbabilityMeasure ν] (u : I) (n : ℕ) :
    quantile ν u ∈ Icc (bracket ν u n).1 (bracket ν u n).2 ∧
      ((bracket ν u n).2 : ℝ) - ((bracket ν u n).1 : ℝ) = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
      refine ⟨⟨(quantile ν u).property.1, (quantile ν u).property.2⟩, ?_⟩
      simp [bracket]
  | succ n ih =>
      obtain ⟨⟨hl, hr⟩, hlen⟩ := ih
      let m := OMA.S_mo_75689.midpoint (bracket ν u n).1 (bracket ν u n).2
      have hm : (m : ℝ) = (((bracket ν u n).1 : ℝ) + (bracket ν u n).2) / 2 := rfl
      rw [bracket, pow_succ]
      change quantile ν u ∈ Icc (if ENNReal.ofReal (u : ℝ) ≤ ν (Iic m)
        then ((bracket ν u n).1, m) else (m, (bracket ν u n).2)).1 _ ∧ _
      split
      · next h => exact ⟨⟨hl, (quantile_le ν u m).mpr h⟩, by
          change (m : ℝ) - ((bracket ν u n).1 : ℝ) = _
          rw [hm, ← hlen]
          ring⟩
      · next h => exact ⟨⟨(lt_of_not_ge (fun hq => h ((quantile_le ν u m).mp hq))).le, hr⟩, by
          change ((bracket ν u n).2 : ℝ) - (m : ℝ) = _
          rw [hm, ← hlen]
          ring⟩

/-- Left rays are sufficient to test both measurability and the distribution. -/
private theorem quantile_law (ν : Measure I) [IsProbabilityMeasure ν]
    (U : Measure I) [IsProbabilityMeasure U]
    (hU : ∀ x : I, U (Iic x) = ENNReal.ofReal (x : ℝ)) :
    Measurable (quantile ν) ∧ U.map (quantile ν) = ν := by
  let bound : I → I := fun x => ⟨(ν (Iic x)).toReal, ENNReal.toReal_nonneg,
    by simpa using (ENNReal.toReal_mono ENNReal.one_ne_top
      (show ν (Iic x) ≤ 1 from prob_le_one))⟩
  have hpre (x : I) : quantile ν ⁻¹' Iic x = Iic (bound x) := by
    ext u
    exact (quantile_le ν u x).trans
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν (Iic x)))
  have hq : Measurable (quantile ν) := measurable_of_Iic fun x => by
    rw [hpre]
    exact measurableSet_Iic
  refine ⟨hq, Measure.ext_of_Iic _ _ fun x => ?_⟩
  rw [Measure.map_apply hq measurableSet_Iic, hpre, hU]
  exact ENNReal.ofReal_toReal (measure_ne_top ν _)

private theorem normalize {E : Type} [MeasurableSpace E] (μ : Measure E)
    (hpos : 0 < μ univ) (hfin : μ univ ≠ ∞) :
    IsProbabilityMeasure ((μ univ)⁻¹ • μ) := by
  constructor
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin]

private theorem finite_of_normalizable {E : Type} [MeasurableSpace E] (μ : Measure E)
    (h : ∃ c : ℝ≥0∞, IsProbabilityMeasure (c • μ)) : μ univ ≠ ∞ := by
  rintro hinf
  obtain ⟨c, hc⟩ := h
  have ht : (c • μ) univ = 1 := hc.measure_univ
  rw [Measure.smul_apply, smul_eq_mul, hinf] at ht
  by_cases h0 : c = 0
  · simp [h0] at ht
  · exact ENNReal.one_ne_top (ht.symm.trans (ENNReal.mul_top h0))

/-- Decoding the quantile pushes the uniform law to P. -/
private theorem decoded {E : Type} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (U : Measure I) [IsProbabilityMeasure U]
    (hU : ∀ x : I, U (Iic x) = ENNReal.ofReal (x : ℝ))
    (g : E → I) (d : I → E) (h : coding g d) :
    Measurable (d ∘ quantile (P.map g)) ∧ U.map (d ∘ quantile (P.map g)) = P := by
  obtain ⟨hg, hd, hleft⟩ := h
  have : IsProbabilityMeasure (P.map g) := Measure.isProbabilityMeasure_map hg.measurable.aemeasurable
  obtain ⟨hq, hlaw⟩ := quantile_law (P.map g) U hU
  refine ⟨hd.comp hq, ?_⟩
  rw [← Measure.map_map hd hq, hlaw, Measure.map_map hd hg.measurable,
    hleft.id, Measure.map_id]

private theorem in_set {E : Type} [MeasurableSpace E] (μ : Measure E) (F : Set E)
    (hF : MeasurableSet F) (c : ℝ≥0∞) (U : Measure I) (f : I → E)
    (hf : Measurable f) (hlaw : U.map f = c • μ.restrict F) :
    ∀ᵐ u ∂U, f u ∈ F := by
  rw [ae_iff]
  change U (f ⁻¹' Fᶜ) = 0
  rw [← Measure.map_apply hf hF.compl, hlaw, Measure.smul_apply, Measure.restrict_apply hF.compl]
  simp

private theorem uniform_Iic (x : I) : uniform (Iic x) = ENNReal.ofReal (x : ℝ) := by
  unfold uniform
  rw [comap_subtype_coe_apply measurableSet_Icc, image_subtype_val_Icc_Iic,
    Real.volume_Icc, sub_zero]

private theorem uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  have h : Iic (1 : I) = univ := eq_univ_of_forall fun _ => unitInterval.le_one'
  rw [← h, uniform_Iic]
  simp

private theorem exists_coding (E : Type) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] :
    ∃ (g : E → I) (d : I → E), coding g d := by
  have hI : ¬ Countable I := by
    intro h
    have hz := (Set.to_countable (Icc (0 : ℝ) 1)).measure_zero volume
    simp [Real.volume_Icc] at hz
  let e : ℝ ≃ᵐ I := PolishSpace.measurableEquivOfNotCountable (not_countable (α := ℝ)) hI
  obtain ⟨g, hg⟩ := exists_measurableEmbedding_real E
  have h := e.measurableEmbedding.comp hg
  exact ⟨_, h.invFun, h, h.measurable_invFun, h.leftInverse_invFun⟩

end MO75689

theorem OMA.solution : type_of% @OMA.S_mo_75689.main := by
  intro E _ _ _ _ _ F hF s hpos
  let μ := (μH[s] : Measure E).restrict F
  let M := μH[s] F
  have hmass : μ univ = M := Measure.restrict_apply_univ F
  have hnorm (ht : M ≠ ∞) : IsProbabilityMeasure (M⁻¹ • μ) := by
    rw [← hmass]
    exact MO75689.normalize μ (hmass.symm ▸ hpos) (hmass.symm ▸ ht)
  refine ⟨⟨fun h => ?_, fun ht => ⟨M⁻¹, hnorm ht⟩⟩, fun ht => ?_⟩
  · change M ≠ ∞
    rw [← hmass]
    exact MO75689.finite_of_normalizable μ h
  refine ⟨MO75689.exists_coding E, ?_⟩
  intro g d hc
  let P := M⁻¹ • μ
  have : IsProbabilityMeasure P := hnorm ht
  have : IsProbabilityMeasure uniform := MO75689.uniform_prob
  have : IsProbabilityMeasure (P.map g) :=
    Measure.isProbabilityMeasure_map hc.1.measurable.aemeasurable
  obtain ⟨hmeas, hlaw⟩ := MO75689.decoded P uniform MO75689.uniform_Iic g d hc
  exact ⟨hmeas, hlaw, MO75689.in_set μH[s] F hF M⁻¹ uniform _ hmeas hlaw,
    MO75689.bisect (P.map g)⟩
