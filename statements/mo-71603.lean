import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# First-order perturbation with a derivative of the Dirac delta

Source: https://mathoverflow.net/questions/71603
Credit: @yuanli19960805

In the spectral variable p put D(p) = λ⁰(p) − λ⁰(q), d = λ¹(q) − f¹(q).
The first-order equation is D U = d δ_q − h δ'_q − g. We ask for a
distributional correction U consisting of any locally integrable function
and point terms up to order r. The signs (−1)^j are absorbed in the
coefficients. The source acts by d φ(q) + h φ'(q) − ∫ g φ.

We retain the convergence assumption for the ordinary quotient term of (4),
locally on tests, and allow any smooth spectral gap D including flat zeros.
The criterion applies for every proposed eigenvalue shift d. In particular,
for the free Laplacian dispersion p² and a nonzero δ' perturbation, the least
required order is 2 away from q = 0 and 3 at q = 0. This concerns the formal
first-order equation, with no convergence claim about a full perturbation series.
-/

namespace OMA.S_mo_71603

open MeasureTheory Finset
open scoped ContDiff

def HasCorrection (D g : ℝ → ℂ) (q : ℝ) (d h : ℂ) (r : ℕ) : Prop :=
  ∃ v : ℝ → ℂ, LocallyIntegrable v volume ∧ ∃ c : ℕ → ℂ,
    ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ p : ℝ, v p * (D p * φ p)) +
        (∑ j ∈ range (r+1), c j * iteratedDeriv j (D * φ) q) =
        d * φ q + h * deriv φ q - ∫ p : ℝ, g p * φ p

theorem main :
    (∀ (D g : ℝ → ℂ) (q : ℝ) (d h : ℂ) (r : ℕ),
      ContDiff ℝ ∞ D → D q = 0 → LocallyIntegrable g volume →
      (∀ᵐ p ∂volume, D p ≠ 0 ∨ g p = 0) →
      LocallyIntegrable (fun p => -g p / D p) volume →
      (HasCorrection D g q d h r ↔
        (d = 0 ∧ h = 0) ∨ ∃ m : ℕ, 0 < m ∧ m ≤ r ∧
          (∀ j : ℕ, j < m → iteratedDeriv j D q = 0) ∧ iteratedDeriv m D q ≠ 0 ∧
          (h = 0 ∨ m < r))) ∧
    (∀ (q : ℝ) (d h : ℂ) (r : ℕ), h ≠ 0 →
      (HasCorrection (fun p => (p : ℂ)^2 - (q : ℂ)^2) (fun _ => 0) q d h r ↔
        (if q = 0 then 3 else 2) ≤ r)) := by
  sorry

end OMA.S_mo_71603
