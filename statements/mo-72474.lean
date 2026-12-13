import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Axioms for zeta functions with exceptional real zeros

Source: https://mathoverflow.net/questions/72474
Question by Marius Overholt (CC BY-SA).
Credit: @yuanli19960805

For an axiomatic framework beyond the Selberg class see Booker's L-data,
arXiv:1308.3067, Definition 1.3. The questioner's geometric example in the
comments is the compact hyperbolic surface case. Its spectral determinant
involves Δ − s(1−s), see Kurokawa, Wakayama and Yamasaki, arXiv:1011.3093,
introduction and (1.1).

We give sufficient spectral product axioms for a modified RH. Use any
positive sequence of reciprocal spectral parameters with summable squares
and any nonnegative multiplicity at zero. The theorem classifies every
zero, proves finiteness of the real exceptions, detects the small spectrum
and exhibits a single example with both kinds of zeros. This does not
assert a modified RH for all L-data or assume a geometric trace formula.
-/

namespace OMA.S_mo_72474

open Complex Set
open scoped ComplexConjugate

def spectral (s : ℂ) : ℂ := s * (1 - s)

noncomputable def factor (a : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (1 - a n * z) * Complex.exp (a n * z)

noncomputable def product (a : ℕ → ℝ) (z : ℂ) : ℂ := ∏' n, factor a n z

noncomputable def completed (m : ℕ) (a : ℕ → ℝ) (s : ℂ) : ℂ :=
  spectral s ^ m * product a (spectral s)

noncomputable def sample (n : ℕ) : ℝ := (16 / 3) * (3 / 8) ^ n

noncomputable def symmetricPolynomial (s : ℂ) : ℂ := (spectral s - 19 / 16) ^ 2 + 1 / 4

theorem main :
    (∀ (m : ℕ) (a : ℕ → ℝ), (∀ n, 0 < a n) → Summable (fun n => (a n) ^ 2) →
      HasProdLocallyUniformlyOn (factor a) (product a) univ ∧
      Differentiable ℂ (completed m a) ∧
      (∀ s : ℂ, completed m a (1 - s) = completed m a s ∧
        completed m a (conj s) = conj (completed m a s)) ∧
      (∀ s : ℂ, completed m a s = 0 ↔
        (0 < m ∧ (s = 0 ∨ s = 1)) ∨ ∃ n, (a n : ℂ) * spectral s = 1) ∧
      (∀ s : ℂ, completed m a s = 0 →
        s.re = 1 / 2 ∨ (s.im = 0 ∧ 0 ≤ s.re ∧ s.re ≤ 1)) ∧
      {s : ℂ | completed m a s = 0 ∧ s.im = 0}.Finite ∧
      ((∃ x : ℝ, 1 / 2 < x ∧ x < 1 ∧ completed m a x = 0) ↔ ∃ n, 4 < a n)) ∧
    ((∀ n, 0 < sample n) ∧ Summable (fun n => (sample n) ^ 2) ∧
      completed 0 sample (3 / 4) = 0 ∧ completed 0 sample (1 / 4) = 0 ∧
      completed 0 sample (1 / 2 + I / 2) = 0) ∧
    (Differentiable ℂ symmetricPolynomial ∧
      (∀ s : ℂ, symmetricPolynomial (1 - s) = symmetricPolynomial s ∧
        symmetricPolynomial (conj s) = conj (symmetricPolynomial s)) ∧
      symmetricPolynomial (1 / 4 + I) = 0) := by
  sorry

end OMA.S_mo_72474
