import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# What's the role of commutation relations in stochastic mechanics?

Source: https://mathoverflow.net/questions/350614
Credit: @yuanli19960805

The post compares different endpoint conventions for a Brownian increment, then asks
for genuine stochastic commutation and uncertainty relations. The reply points to
P. Biane, "Itô's stochastic calculus and Heisenberg commutation relations", and
T. Koide and T. Kodama, "Generalization of uncertainty relation for quantum and
stochastic systems". Here we derive a finite-step answer directly.

At a common endpoint the scalar commutator vanishes. At different endpoints the
difference equals the squared increment divided by the time step. For a Brownian
increment of duration v the mean is zero, the mean of the ordered difference is
one, and the difference quotient has second moment 1/v. For any sequence of
positive steps tending to zero the quotients almost surely have no finite limit.
Only their marginal Gaussian laws are used. This applies at any given deterministic
time, with no simultaneous assertion over all times.

For the generalization take any finite stationary Markov chain of full support,
including nonreversible chains. Q multiplies by the coordinate q. The matrix P
is skew for the stationary inner product. On the constant state it gives half the
difference of the forward and backward conditional mean velocities. The theorem
computes the operator commutator PQ-QP, bounds its expectation in every real
state by a product of uncertainties, and proves that its constant-state expectation
is the expected squared increment divided by elapsed time.

In particular, sd(q) sd(P1) ≥ E[(q_next-q_now)²]/(2h). The theorem uses the
equivalent squared form. A deterministic alternating chain on two points attains
equality with a nonzero right side.
-/

namespace OMA.S_mo_350614

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- Two different endpoint evaluations, as in the question. -/
noncomputable def ordered (x d h : ℝ) : ℝ :=
  (d / h) * (x + d) - x * (d / h)

variable {ι : Type*} [Fintype ι]

/-- A finite Markov transition matrix with a strictly positive stationary distribution. -/
def Stationary (π : ι → ℝ) (p : ι → ι → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ (∑ i, π i) = 1 ∧
  (∀ i j, 0 ≤ p i j) ∧ (∀ i, (∑ j, p i j) = 1) ∧
  ∀ j, (∑ i, π i * p i j) = π j

noncomputable def edge (π : ι → ℝ) (p : ι → ι → ℝ) (i j : ι) : ℝ :=
  (π i * p i j + π j * p j i) / 2

noncomputable def reversed (π : ι → ℝ) (p : ι → ι → ℝ) (i j : ι) : ℝ :=
  π j * p j i / π i

noncomputable def dot (π f g : ι → ℝ) : ℝ := ∑ i, π i * f i * g i

/-- Coordinate multiplication and the skew difference operator for observable q. -/
noncomputable def Q (q f : ι → ℝ) (i : ι) : ℝ := q i * f i

noncomputable def P (π : ι → ℝ) (p : ι → ι → ℝ) (q : ι → ℝ) (h : ℝ)
    (f : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, edge π p i j * (q j - q i) * f j) / (h * π i)

noncomputable def bracket (π : ι → ℝ) (p : ι → ι → ℝ) (q : ι → ℝ) (h : ℝ)
    (f : ι → ℝ) (i : ι) : ℝ :=
  P π p q h (Q q f) i - q i * P π p q h f i

/-- Expected square increment per unit time under the stationary pair law. -/
noncomputable def rate (π : ι → ℝ) (p : ι → ι → ℝ) (q : ι → ℝ) (h : ℝ) : ℝ :=
  (∑ i, ∑ j, π i * p i j * (q j - q i) ^ 2) / h

noncomputable def varianceAt (π q f : ι → ℝ) (a : ℝ) : ℝ :=
  ∑ i, π i * ((q i - a) * f i) ^ 2

noncomputable def energy (π : ι → ℝ) (p : ι → ι → ℝ) (q : ι → ℝ)
    (h : ℝ) (f : ι → ℝ) : ℝ := ∑ i, π i * (P π p q h f i) ^ 2

theorem main :
    (∀ x d h : ℝ, d / h * x - x * (d / h) = 0 ∧ ordered x d h = d ^ 2 / h) ∧
    (∀ v : ℝ≥0, 0 < v →
      (∫ d, d ∂gaussianReal 0 v) = 0 ∧
      (∀ x : ℝ, (∫ d, ordered x d v ∂gaussianReal 0 v) = 1) ∧
      (∫ d, (d / (v : ℝ)) ^ 2 ∂gaussianReal 0 v) = (v : ℝ)⁻¹) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : ℕ → ℝ≥0) (d : ℕ → Ω → ℝ),
      (∀ n, 0 < v n) → Tendsto v atTop (𝓝 0) →
      (∀ n, Measurable (d n)) → (∀ n, μ.map (d n) = gaussianReal 0 (v n)) →
      ∀ᵐ ω ∂μ, ¬ ∃ L : ℝ, Tendsto (fun n => d n ω / v n) atTop (𝓝 L)) ∧
    (∀ {ι : Type*} [Fintype ι] (π : ι → ℝ) (p : ι → ι → ℝ) (q : ι → ℝ) (h : ℝ),
      Stationary π p → 0 < h →
      (∀ i, (∑ j, reversed π p i j) = 1 ∧
        P π p q h 1 i = ((∑ j, p i j * (q j - q i)) / h -
          (∑ j, reversed π p i j * (q i - q j)) / h) / 2) ∧
      (∀ f g, dot π f (P π p q h g) = -dot π g (P π p q h f)) ∧
      (∀ f i, bracket π p q h f i =
        (∑ j, edge π p i j * (q j - q i) ^ 2 * f j) / (h * π i)) ∧
      (∀ f a, (dot π f (bracket π p q h f)) ^ 2 ≤
        4 * varianceAt π q f a * energy π p q h f) ∧
      (∑ i, π i * P π p q h 1 i) = 0 ∧
      dot π 1 (bracket π p q h 1) = rate π p q h ∧
      rate π p q h ^ 2 ≤ 4 * varianceAt π q 1 (∑ i, π i * q i) * energy π p q h 1) ∧
    (∃ (π : Fin 2 → ℝ) (p : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → ℝ),
      Stationary π p ∧ rate π p q 1 = 1 ∧
      rate π p q 1 ^ 2 = 4 * varianceAt π q 1 (∑ i, π i * q i) * energy π p q 1 1) := by
  sorry

end OMA.S_mo_350614
