import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Lyapunov exponent using OpenTSTool

Source: https://mathoverflow.net/questions/75052
Credit: @yuanli19960805

The post asks how to interpret an all-positive plot ranging from zero to ten
when the expected Lyapunov spectrum has three signs. The reply refers to
U. Parlitz, "Nonlinear Time-Series Analysis" (1998), pp. 223–224,
DOI 10.1007/978-1-4615-5703-6_8. We use the actual calculation in
OpenTSTOOL, largelyap.cpp, lines 89–146, distributed with hctsa v1.10.
https://github.com/benfulcher/hctsa/blob/8367ad25bda4f109e557ce6ea0772251bf05c2a8/Toolboxes/OpenTSTOOL/mex-dev/NN/largelyap.cpp

The horizontal coordinate is prediction lag. Each ordinate averages base-two
logarithms of distance ratios over accepted pairs of neighboring trajectories.
For positive distances an ordinate of ten means a geometric mean expansion
by 1024. The zero-distance warning in the implementation signals data outside
this interpretation.

To estimate the largest exponent, take a slope on an approximately linear
rising interval after short transients and before saturation. For lags counted
in samples multiply the slope by ln(2) and divide by the sampling interval h.
With physical time on the horizontal axis only the ln(2) conversion is needed.
The theorem verifies this rule and gives a quantitative error bound under an
approximate exponential separation law. If the curve stays bounded, a secant
from the origin to an arbitrarily late time will instead converge to zero.

For a finite-dimensional diagonal map we compute the exponent in every
nonzero direction. A collection of pairs with a nonzero displacement along a
fastest expanding coordinate recovers the largest rate by averaging. In three
dimensions the same curve k at lag k, hence 0 through 10 at the first eleven
lags, occurs with exponents ln(2), zero, and any prescribed negative b.
Recovering the whole spectrum calls for independent tangent directions, for
example via repeated QR steps. The post supplies no trajectory or sampling
interval from which to estimate numerical exponents of Chua's oscillator.
-/

namespace OMA.S_mo_75052

open Filter Topology Real

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Prediction error at lag k in bits. The index i runs over the selected pairs.
The code skips zero future distances in the numerator. -/
def curve (d : ι → ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i, if 0 < d i k then log (d i k) - log (d i 0) else 0) /
    (Fintype.card ι * log 2)

/-- Secant estimate, in natural logarithms per time unit for sampling interval h. -/
def estimate (d : ι → ℕ → ℝ) (a b : ℕ) (h : ℝ) : ℝ :=
  log 2 * (curve d b - curve d a) / ((b - a : ℕ) * h)

/-- Distance between two trajectories initially separated by x under the diagonal
map that multiplies coordinate i by exp(r i) per sample. -/
def distance (r x : κ → ℝ) (k : ℕ) : ℝ :=
  sqrt (∑ i, (x i * exp ((k : ℝ) * r i))^2)

/-- The Lyapunov exponent in the direction of a nonzero displacement. -/
def Growth (r x : κ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun k : ℕ => (log (distance r x k) - log (distance r x 0)) / k) atTop (𝓝 c)

def axis (j i : Fin 3) : ℝ := if i = j then 1 else 0

def model (b : ℝ) (i : Fin 3) : ℝ := if i = 0 then log 2 else if i = 1 then 0 else b

end

theorem main :
    (∀ (ι : Type) [Fintype ι] [Nonempty ι] (d : ι → ℕ → ℝ), (∀ i k, 0 < d i k) →
      curve d 0 = 0 ∧
      (∀ k, (∏ i, d i k / d i 0) = exp (Fintype.card ι * (curve d k * log 2))) ∧
      (∀ k, curve d k = 10 → (∏ i, d i k / d i 0) = 1024 ^ Fintype.card ι) ∧
      (∀ (h M : ℝ), 0 < h → (∀ k, |curve d k| ≤ M) →
        Tendsto (fun k : ℕ => estimate d 0 k h) atTop (𝓝 0)) ∧
      (∀ (a b : ℕ) (h c : ℝ), a < b → 0 < h →
        ((∀ i, d i b = d i a * exp (c * ((b-a : ℕ) * h))) → estimate d a b h = c) ∧
        (∀ ε : ℝ, (∀ i, |log (d i b) - log (d i a) - c * ((b-a : ℕ) * h)| ≤ ε) →
          |estimate d a b h - c| ≤ ε / ((b-a : ℕ) * h)))) ∧
    (∀ (κ : Type) [Fintype κ] (r x : κ → ℝ) (j : κ), x j ≠ 0 →
      (∀ i, x i ≠ 0 → r i ≤ r j) → Growth r x (r j)) ∧
    (∀ (ι κ : Type) [Fintype ι] [Nonempty ι] [Fintype κ]
      (r : κ → ℝ) (v : ι → κ → ℝ) (j : κ), (∀ i, r i ≤ r j) → (∀ s, v s j ≠ 0) →
      Tendsto (fun k : ℕ => log 2 * curve (fun s => distance r (v s)) k / k)
        atTop (𝓝 (r j))) ∧
    (∀ b : ℝ, b < 0 → 0 < log 2 ∧ Growth (model b) (axis 0) (log 2) ∧
      Growth (model b) (axis 1) 0 ∧ Growth (model b) (axis 2) b ∧
      ∀ k : ℕ, curve (fun _ : Unit => distance (model b) (axis 0)) k = k) := by
  sorry

end OMA.S_mo_75052
