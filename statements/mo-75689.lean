import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform distribution with respect to Hausdorff measure

Source: https://mathoverflow.net/questions/75689
Question by Igor Rivin (CC BY-SA).
Credit: @yuanli19960805

We address the uniform sampling question. The ambient space can be any standard
Borel metric space with its Borel measurable sets, in particular Euclidean space.
The fractal is a Borel set F of positive Hausdorff mass. A uniform distribution
means a probability measure proportional to the restriction of that measure to F.

The construction uses one uniform input u and a measurable encoding into [0,1].
At each stage it compares u to the normalized mass below the midpoint in the
encoded order. With exact mass queries the first n comparisons locate the
encoded sample in an interval of length 2⁻ⁿ. The error bound is in the code
coordinate. No effective presentation of an arbitrary Borel set is assumed.
The theorem includes existence of a coding and proves the law for every such
coding. It also covers the obstruction when the Hausdorff mass is infinite.
-/

namespace OMA.S_mo_75689

open MeasureTheory Set
open scoped unitInterval ENNReal
noncomputable section

/-- Lebesgue probability on the unit interval, written as a pullback. -/
def uniform : Measure I := (volume : Measure ℝ).comap (fun x : I => (x : ℝ))

/-- The inverse cumulative mass function, with the lower endpoint at zero. -/
def quantile (ν : Measure I) (u : I) : I :=
  sSup {x : I | ν (Iic x) < ENNReal.ofReal (u : ℝ)}

def midpoint (a b : I) : I :=
  ⟨((a : ℝ) + b) / 2, by
    constructor
    · linarith [a.property.1, b.property.1]
    · linarith [a.property.2, b.property.2]⟩

/-- The interval retained after n comparisons with cumulative masses. -/
def bracket (ν : Measure I) (u : I) : ℕ → I × I
  | 0 => (0, 1)
  | n + 1 =>
    let p := bracket ν u n
    let m := midpoint p.1 p.2
    if ENNReal.ofReal (u : ℝ) ≤ ν (Iic m) then (p.1, m) else (m, p.2)

/-- Encoding and decoding a point of the ambient space. -/
def coding {E : Type} [MeasurableSpace E] (g : E → I) (d : I → E) : Prop :=
  MeasurableEmbedding g ∧ Measurable d ∧ Function.LeftInverse d g

theorem main :
    ∀ (E : Type) [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
      [StandardBorelSpace E] [Nonempty E] (F : Set E) (_ : MeasurableSet F)
      (s : ℝ), 0 < μH[s] F →
      let μ := (μH[s] : Measure E).restrict F
      let M := μH[s] F
      ((∃ c : ℝ≥0∞, IsProbabilityMeasure (c • μ)) ↔ M ≠ ∞) ∧
      (M ≠ ∞ →
        (∃ (g : E → I) (d : I → E), coding g d) ∧
        ∀ (g : E → I) (d : I → E), coding g d →
          let P := M⁻¹ • μ
          let ν := P.map g
          let sample := d ∘ quantile ν
          Measurable sample ∧ uniform.map sample = P ∧
          (∀ᵐ u ∂uniform, sample u ∈ F) ∧
          ∀ (u : I) (n : ℕ), let p := bracket ν u n
            quantile ν u ∈ Icc p.1 p.2 ∧
              (p.2 : ℝ) - (p.1 : ℝ) = (1 / 2 : ℝ) ^ n) := by
  sorry

end
end OMA.S_mo_75689
