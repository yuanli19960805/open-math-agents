import OMAStatements.S_mo_474963

open OMA.S_mo_474963
open MeasureTheory Topology Set Filter
open scoped ContDiff

namespace MO474963

private theorem open_iff (U : Set Line) :
    IsOpen U ↔ IsOpen (param false ⁻¹' U) ∧ IsOpen (param true ⁻¹' U) :=
  Iff.rfl

private theorem param_cont (i : Bool) : Continuous (param i) := by
  rw [continuous_def]
  intro U hU
  cases i
  · exact ((open_iff U).mp hU).1
  · exact ((open_iff U).mp hU).2

private theorem left (i : Bool) (x : ℝ) : coord (param i x) = x := by
  by_cases hx : x = 0
  · cases i <;> simp [param, hx, coord]
  · simp [param, hx, coord]

private theorem comp_eq (i : Bool) : coord ∘ param i = id :=
  funext (left i)

private theorem param_inj (i : Bool) : Function.Injective (param i) :=
  (show Function.LeftInverse coord (param i) from left i).injective

private theorem coord_cont : Continuous coord := by
  rw [continuous_def]
  intro U hU
  rw [open_iff, ← preimage_comp, ← preimage_comp, comp_eq, comp_eq]
  exact ⟨hU, hU⟩

private theorem singletons : T1Space Line := by
  constructor
  intro a
  have closed (i : Bool) : IsClosed (param i ⁻¹' {a}) := by
    apply Set.Subsingleton.isClosed
    intro x hx y hy
    apply param_inj i
    exact (show param i x = a from hx).trans (show param i y = a from hy).symm
  rw [← isOpen_compl_iff, open_iff, preimage_compl, preimage_compl]
  exact ⟨(closed false).isOpen_compl, (closed true).isOpen_compl⟩

private theorem chart_range (i : Bool) : range (param i) = {param (!i) 0}ᶜ := by
  ext p
  cases p with
  | extra =>
    cases i
    · simp [param]
    · exact iff_of_true ⟨0, by simp [param]⟩ (by simp [param])
  | ordinary x =>
    cases i
    · exact iff_of_true ⟨x, by simp [param]⟩ (by simp [param])
    · by_cases hx : x = 0
      · subst x
        simp [param]
        intro y
        split <;> simp_all
      · exact iff_of_true ⟨x, by simp [param, hx]⟩ (by simp [param, hx])

private theorem embedded (i : Bool) : IsOpenEmbedding (param i) := by
  let _ := singletons
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨param_cont i, param_inj i, fun V hV => ?_⟩
  have he : param i '' V = coord ⁻¹' V ∩ range (param i) := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa [left] using hx, x, rfl⟩
    · rintro ⟨ha, x, rfl⟩
      exact ⟨x, by simpa [left] using ha, rfl⟩
  rw [he, chart_range]
  exact (hV.preimage coord_cont).inter isClosed_singleton.isOpen_compl

/-- The punctured line has both origins as limits, which every continuous
map to a Hausdorff target must identify. -/
private theorem origins {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {f : Line → Y} (hf : ∀ i, Continuous (f ∘ param i)) :
    f (param false 0) = f (param true 0) := by
  have he : f ∘ param false =ᶠ[𝓝[≠] (0 : ℝ)] f ∘ param true := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    simp [param, hx']
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hf false).continuousWithinAt.tendsto)
    ((hf true).continuousWithinAt.tendsto) he

private theorem nonHausdorff : ¬ T2Space Line := by
  intro h
  have hx := origins (f := id) param_cont
  simp [param] at hx

private theorem descend {f : Line → ℝ} (hf : ∀ i, Continuous (f ∘ param i)) :
    f = (f ∘ param false) ∘ coord := by
  funext p
  cases p with
  | ordinary t => simp [coord, param]
  | extra => simpa [param, coord] using (origins hf).symm

private theorem agree {f : Line → ℝ} (hf : ∀ i, Continuous (f ∘ param i)) (i : Bool) :
    f ∘ param i = f ∘ param false := by
  calc
    _ = ((f ∘ param false) ∘ coord) ∘ param i :=
      congrArg (fun g => g ∘ param i) (descend hf)
    _ = _ := by rw [Function.comp_assoc, comp_eq, Function.comp_id]

private theorem smooth (f : Line → ℝ) (n : WithTop ℕ∞) :
    (∀ i : Bool, ContDiff ℝ n (f ∘ param i)) ↔
    ∃! g : ℝ → ℝ, ContDiff ℝ n g ∧ f = g ∘ coord := by
  constructor
  · intro h
    refine ⟨f ∘ param false, ⟨h false, descend (fun i => (h i).continuous)⟩, ?_⟩
    rintro g ⟨_, hg⟩
    rw [hg, Function.comp_assoc, comp_eq, Function.comp_id]
  · rintro ⟨g, ⟨hg, rfl⟩, _⟩ i
    rw [Function.comp_assoc, comp_eq, Function.comp_id]
    exact hg

private theorem compare (μ : Measure ℝ) :
    μ.map (param false) = μ.map (param true) ↔ μ {0} = 0 := by
  let _ := singletons
  constructor
  · intro h
    have he := congrArg (fun ν : Measure Line => ν {Line.extra}) h
    have ha : param false ⁻¹' {Line.extra} = ∅ := by
      ext x
      simp [param]
    have hb : param true ⁻¹' {Line.extra} = {0} := by
      ext x
      by_cases hx : x = 0 <;> simp [param, hx]
    have hs : MeasurableSet ({Line.extra} : Set Line) := isClosed_singleton.measurableSet
    change μ.map (param false) {Line.extra} = μ.map (param true) {Line.extra} at he
    rw [Measure.map_apply (param_cont false).measurable hs,
      Measure.map_apply (param_cont true).measurable hs, ha, hb, measure_empty] at he
    exact he.symm
  · intro h
    have hne : ∀ᵐ t ∂μ, t ≠ 0 := by
      rw [ae_iff]
      simpa using h
    apply Measure.map_congr
    filter_upwards [hne] with t ht
    simp [param, ht]

private theorem transport (μ : Measure ℝ) (i : Bool) :
    (μ.map (param i)).map coord = μ ∧
      ∀ f : Line → ℝ, Measurable f →
        (Integrable f (μ.map (param i)) ↔ Integrable (f ∘ param i) μ) ∧
        (∫ p, f p ∂μ.map (param i)) = ∫ t, f (param i t) ∂μ := by
  have hp := (param_cont i).measurable
  constructor
  · rw [Measure.map_map coord_cont.measurable hp, comp_eq, Measure.map_id]
  · intro f hf
    exact ⟨integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable,
      integral_map hp.aemeasurable hf.aestronglyMeasurable⟩

private theorem tests (μ : Measure ℝ) (f : Line → ℝ) (hf : Continuous f) :
    (∫ p, f p ∂μ.map (param false)) = ∫ p, f p ∂μ.map (param true) := by
  rw [((transport μ false).2 f hf.measurable).2, ((transport μ true).2 f hf.measurable).2]
  change (∫ t, (f ∘ param false) t ∂μ) = ∫ t, (f ∘ param true) t ∂μ
  rw [agree (f := f) (fun i => hf.comp (param_cont i)) true]

private theorem fundamental (f : Line → ℝ) (h : ∀ i : Bool, ContDiff ℝ 1 (f ∘ param i)) :
    (∀ (i : Bool) (t : ℝ), lineDeriv f (param i t) = deriv (f ∘ param i) t) ∧
    ∀ (a b : Line), coord a ≤ coord b → ∀ i : Bool,
      (∫ p, lineDeriv f p ∂(volume.restrict (Ioc (coord a) (coord b))).map (param i)) =
        f b - f a := by
  have hc (i : Bool) : Continuous (f ∘ param i) := (h i).continuous
  have hd := (h false).continuous_deriv_one
  have hD : Continuous (lineDeriv f) := hd.comp coord_cont
  constructor
  · intro i t
    rw [lineDeriv, left, agree hc i]
  · intro a b hab i
    rw [integral_map (param_cont i).measurable.aemeasurable hD.aestronglyMeasurable]
    simp only [lineDeriv, left]
    rw [← intervalIntegral.integral_of_le hab]
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (h false).differentiable one_ne_zero t) (hd.intervalIntegrable _ _)]
    exact congrArg₂ (· - ·) (congrFun (descend hc).symm b) (congrFun (descend hc).symm a)

end MO474963

open MO474963

theorem OMA.solution : type_of% @OMA.S_mo_474963.main := by
  exact ⟨singletons, nonHausdorff, coord_cont, fun i => ⟨embedded i, comp_eq i, chart_range i⟩,
    fun μ => ⟨compare μ, transport μ, tests μ⟩, smooth, fundamental⟩
