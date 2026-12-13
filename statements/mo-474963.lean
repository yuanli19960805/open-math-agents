import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Measure theory for non-Hausdorff topological spaces

Source: https://mathoverflow.net/questions/474963
Question and follow-up by user3879995 (CC BY-SA).
Credit: @yuanli19960805

The author asks specifically about integration and differential calculus in a
follow-up comment. For a reference on the group case, see Lisa Valentini,
"Haar measure for non-Hausdorff locally compact groups", arXiv:2309.07644,
cited in the answer. For differential forms see David O'Connell, "A
Non-Hausdorff de Rham Cohomology", arXiv:2310.17151, Figure 1 and §2.3.
The statements here concern Borel measures and ordinary chart derivatives.

On the real line with doubled origin, changing the chart used to transport a
Borel measure has no effect exactly when the original measure has no mass at
zero. Even when the two measures differ, continuous real-valued functions have
the same integrals. We also describe the chartwise smooth functions at every
order and prove a fundamental theorem of calculus on the doubled line.
-/

namespace OMA.S_mo_474963

open MeasureTheory Topology Set
open scoped ContDiff

/-- The ordinary copy of zero and the extra point are the two origins. -/
inductive Line where
  | ordinary (x : ℝ)
  | extra

noncomputable def param (i : Bool) (t : ℝ) : Line :=
  if i = true ∧ t = 0 then .extra else .ordinary t

def coord : Line → ℝ
  | .ordinary x => x
  | .extra => 0

/-- A set is open exactly when its preimage under each parametrization is open. -/
noncomputable instance : TopologicalSpace Line :=
  TopologicalSpace.coinduced (param false) inferInstance ⊔
  TopologicalSpace.coinduced (param true) inferInstance

noncomputable instance : MeasurableSpace Line := borel Line

instance : BorelSpace Line := ⟨rfl⟩

/-- Differentiate in the first chart. Below we prove the same formula in both. -/
noncomputable def lineDeriv (f : Line → ℝ) (p : Line) : ℝ :=
  deriv (f ∘ param false) (coord p)

theorem main :
    T1Space Line ∧ ¬ T2Space Line ∧ Continuous coord ∧
    (∀ i : Bool, IsOpenEmbedding (param i) ∧ coord ∘ param i = id ∧
      range (param i) = {param (!i) 0}ᶜ) ∧
    (∀ μ : Measure ℝ,
      (μ.map (param false) = μ.map (param true) ↔ μ {0} = 0) ∧
      (∀ i : Bool, (μ.map (param i)).map coord = μ ∧
        ∀ f : Line → ℝ, Measurable f →
          (Integrable f (μ.map (param i)) ↔ Integrable (f ∘ param i) μ) ∧
          (∫ p, f p ∂μ.map (param i)) = ∫ t, f (param i t) ∂μ) ∧
      (∀ f : Line → ℝ, Continuous f →
        (∫ p, f p ∂μ.map (param false)) = ∫ p, f p ∂μ.map (param true))) ∧
    (∀ (f : Line → ℝ) (n : WithTop ℕ∞), (∀ i : Bool, ContDiff ℝ n (f ∘ param i)) ↔
      ∃! g : ℝ → ℝ, ContDiff ℝ n g ∧ f = g ∘ coord) ∧
    (∀ f : Line → ℝ, (∀ i : Bool, ContDiff ℝ 1 (f ∘ param i)) →
      (∀ (i : Bool) (t : ℝ), lineDeriv f (param i t) = deriv (f ∘ param i) t) ∧
      ∀ (a b : Line), coord a ≤ coord b → ∀ i : Bool,
        (∫ p, lineDeriv f p ∂(volume.restrict (Ioc (coord a) (coord b))).map (param i)) =
          f b - f a) := by
  sorry

end OMA.S_mo_474963
