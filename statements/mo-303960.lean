import Mathlib.Analysis.Complex.Basic

/-!
# Moment and resolvent methods for empirical spectra

Source: https://mathoverflow.net/questions/303960
Credit: @yuanli19960805

The question asks what information is harder to obtain from moments than
from the normalized resolvent, and the title also asks about the converse.
We give two quantitative worst-case comparisons. We use the eigenvalue
formulas from the question. A family of real eigenvalues is realized by the
Hermitian diagonal matrix with these entries, and indices count multiplicity.

For any moment budget k, two disjoint simple spectra of size N = 2^k
partition the uniform grid in [0,1) of step 1/(2N). Their moments agree
through order k, yet at height 1/(tN) the imaginary parts of their
resolvents differ by at least t − 8/t for every t ≥ 4.

Conversely, without a spectral bound, even all positive-order moments can
differ by any prescribed amount while the transforms stay uniformly within
2/(Nh) on the entire half-plane of heights at least h > 0.
-/

namespace OMA.S_mo_303960

open Finset

noncomputable def moment (s : Finset ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ i ∈ s, x i ^ j) / s.card

noncomputable def stieltjes (s : Finset ℕ) (x : ℕ → ℝ) (z : ℂ) : ℂ :=
  (∑ i ∈ s, ((x i : ℂ) - z)⁻¹) / (s.card : ℂ)

noncomputable def grid (n i : ℕ) : ℝ := (i : ℝ) / (2 * (n : ℝ))

theorem main :
    (∀ k : ℕ, let n : ℕ := 2^k
      ∃ s u : Finset ℕ, s.card = n ∧ u.card = n ∧ Disjoint s u ∧
        s ∪ u = range (2*n) ∧
        (∀ j : ℕ, j ≤ k → moment s (grid n) j = moment u (grid n) j) ∧
        ∀ t : ℝ, 4 ≤ t →
          let z := Complex.I / ((t * n : ℝ) : ℂ)
          t - 8/t ≤ (stieltjes s (grid n) z).im - (stieltjes u (grid n) z).im) ∧
    (∀ n : ℕ, 0 < n → ∀ M : ℝ, 0 ≤ M →
      ∃ x y : ℕ → ℝ,
        (∀ j : ℕ, 1 ≤ j → M ≤ moment (range n) x j - moment (range n) y j) ∧
        (∀ h : ℝ, 0 < h → ∀ z : ℂ, h ≤ z.im →
          ‖stieltjes (range n) x z - stieltjes (range n) y z‖ ≤ 2 / (n * h))) := by
  sorry

end OMA.S_mo_303960
