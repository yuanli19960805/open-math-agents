import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Self-adjoint perturbations beyond relative boundedness

Source: https://mathoverflow.net/questions/155125
Credit: @yuanli19960805

The question asks for classes of perturbations preserving self-adjointness,
including ones outside the relatively bounded case, and for perturbations
preserving negative semidefiniteness.

For every real or complex Hilbert space and every self-adjoint T, take
B = −T² − sI with s ≥ 0. The graph formula specifies the full natural
domain of the square, consisting of x in dom(T) with Tx also in dom(T).
The sum is the ordinary operator sum on the intersection of domains.
The perturbation preserves nonpositivity of the quadratic form even when
added to a different operator A. It is relatively T-bounded
only when T is bounded on its domain.
-/

namespace OMA.S_mo_155125

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

def NonpositiveForm (T : E →ₗ.[𝕜] E) : Prop :=
  ∀ x : T.domain, RCLike.re (inner 𝕜 (x : E) (T x)) ≤ 0

def RelativelyBounded (B T : E →ₗ.[𝕜] E) : Prop :=
  T.domain ≤ B.domain ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    ∀ x y z : E, (x, y) ∈ T.graph → (x, z) ∈ B.graph →
      ‖z‖ ≤ a * ‖x‖ + b * ‖y‖

theorem main :
    ∀ (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
      [CompleteSpace E] (T : E →ₗ.[𝕜] E), IsSelfAdjoint T → ∀ s : ℝ, 0 ≤ s →
      ∃ B : E →ₗ.[𝕜] E,
        (∀ x u : E, (x, u) ∈ B.graph ↔
          ∃ y z : E, (x, y) ∈ T.graph ∧ (y, z) ∈ T.graph ∧ u = -z - (s : 𝕜) • x) ∧
        IsSelfAdjoint B ∧ NonpositiveForm B ∧ IsSelfAdjoint (T + B) ∧
        (∀ A : E →ₗ.[𝕜] E, NonpositiveForm A → NonpositiveForm (A + B)) ∧
        (RelativelyBounded B T ↔
          ∃ C : ℝ, 0 ≤ C ∧ ∀ x : T.domain, ‖T x‖ ≤ C * ‖(x : E)‖) := by
  sorry

end OMA.S_mo_155125
