import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stochastic calculus using non-Brownian motion

Source: https://mathoverflow.net/questions/285000
Credit: @yuanli19960805

The question asks how to specify non-Gaussian noise, specifically Weibull, and whether
a multiplier on Brownian noise suffices. Its author also asks in the comments about
putting an uncentred Weibull draw times the square root of the time step in Euler's scheme.

A one-step law leaves the temporal dependence unspecified. We exhibit two different joint
laws with the same Weibull marginals. One construction takes independent uniforms, applies
the inverse survival transform, and uses the resulting marks at the positive integers.
Every unit-time increment of that driver has the requested law. For arbitrary scalar
coefficients G measurable in the state and any given deterministic drift flow for F,
we construct measurable path segments for the resulting jump equation. The marks are
the noise increments, before multiplication by G. No uniqueness of an unspecified
dynamics or global ODE existence for arbitrary F is assumed.

For the multiplier question, any L¹ limit of simple predictable sums against a martingale
has mean zero. A positive Weibull increment is impossible in this class, which includes
the usual square-integrable Itô integrals. We assume only the martingale increment
identity on past events, so the obstruction does not require Gaussianity.

There is a further obstruction if one wants stationary independent increments of a fixed
Weibull shape at all time scales. Already the two-step sum cannot have that shape at
any scale, even if independence is required only at equal thresholds. This does not
assert that every Weibull distribution fails to be infinitely divisible.

Finally the proposed uncentred Euler prescription diverges to positive infinity in
probability by time one even in the scalar case F = 0, G = 1, X₀ = 0. This conclusion
uses only the marginal laws of the draws. It applies in particular to independent draws.
-/

namespace OMA.S_mo_285000

open MeasureTheory Filter Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The Weibull survival function at a nonnegative threshold, scale a, shape k. -/
noncomputable def survival (a k x : ℝ) : ℝ := Real.exp (-((x / a) ^ k))

def Weibull (μ : Measure Ω) (a k : ℝ) (Y : Ω → ℝ) : Prop :=
  Measurable Y ∧ ∀ x : ℝ, 0 ≤ x → μ.real {ω | x < Y ω} = survival a k x

/-- Independent uniforms, expressed by their finite joint distribution functions. -/
def UniformInputs (μ : Measure Ω) (U : ℕ → Ω → ℝ) : Prop :=
  (∀ i, Measurable (U i)) ∧ (∀ i ω, 0 < U i ω ∧ U i ω ≤ 1) ∧
  ∀ (s : Finset ℕ) (u : ℕ → ℝ), (∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) →
    μ.real {ω | ∀ i ∈ s, U i ω < u i} = ∏ i ∈ s, u i

noncomputable def marks (a k : ℝ) (U : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  a * (-Real.log (U i ω)) ^ k⁻¹

/-- Start the ordinary deterministic drift at time n from state z. -/
def SolvesDrift (F : ℝ → ℝ → ℝ) (φ : ℕ → ℝ → ℝ → ℝ) : Prop :=
  (∀ n t, Measurable (fun z => φ n z t)) ∧
  ∀ n z, φ n z n = z ∧
    ContinuousOn (φ n z) (Set.Icc (n : ℝ) (n + 1)) ∧
    ∀ t ∈ Set.Ioo (n : ℝ) (n + 1), HasDerivAt (φ n z) (F t (φ n z t)) t

/-- Path segments run from immediately after jump n until just before jump n+1.
They solve dX = F(t,X)dt + G(t,X₋)dJ, with J jumping by Y n at time n+1. -/
def JumpSolution (F G : ℝ → ℝ → ℝ) (x₀ : ℝ) (Y : ℕ → Ω → ℝ)
    (X : ℕ → ℝ → Ω → ℝ) : Prop :=
  (∀ n t, Measurable (X n t)) ∧ (∀ ω, X 0 0 ω = x₀) ∧
  ∀ n ω, ContinuousOn (fun t => X n t ω) (Set.Icc (n : ℝ) (n + 1)) ∧
    (∀ t ∈ Set.Ioo (n : ℝ) (n + 1),
      HasDerivAt (fun s => X n s ω) (F t (X n t ω)) t) ∧
    X (n + 1) (n + 1) ω =
      X n (n + 1) ω + G (n + 1) (X n (n + 1) ω) * Y n ω

/-- Finite linear combinations of increments times indicators known at the left endpoint. -/
def PredictableSum (ℱ : ℝ → MeasurableSpace Ω) (W : ℝ → Ω → ℝ) (S : Ω → ℝ) : Prop :=
  ∃ (n : ℕ) (s t c : Fin n → ℝ) (A : Fin n → Set Ω),
    (∀ i, s i < t i ∧ MeasurableSet[ℱ (s i)] (A i)) ∧
    ∀ ω, S ω = ∑ i, c i * (A i).indicator (fun x => W (t i) x - W (s i) x) ω

/-- L¹ limits of simple predictable stochastic integrals.
This includes all square-integrable Itô integrals on a probability space. -/
def IntegralLimit (μ : Measure Ω) (ℱ : ℝ → MeasurableSpace Ω)
    (W : ℝ → Ω → ℝ) (Y : Ω → ℝ) : Prop :=
  Integrable Y μ ∧ ∃ S : ℕ → Ω → ℝ, (∀ n, PredictableSum ℱ W (S n)) ∧
    Tendsto (fun n => ∫ ω, ‖Y ω - S n ω‖ ∂μ) atTop (𝓝 0)

/-- Scalar output at time 1 for zero drift and unit noise coefficient, with n equal steps. -/
noncomputable def euler (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, Y i ω) / Real.sqrt n

/-- A jump clock at the positive integers. -/
noncomputable def driver (Y : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range ⌊t⌋₊, Y i ω

theorem main :
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (a k : ℝ), 0 < a → 0 < k →
    (∀ U : ℕ → Ω → ℝ, UniformInputs μ U →
      (∀ i, Weibull μ a k (marks a k U i)) ∧
      (∀ (s : Finset ℕ) (x : ℕ → ℝ), (∀ i ∈ s, 0 ≤ x i) →
        μ.real {ω | ∀ i ∈ s, x i < marks a k U i ω} =
          ∏ i ∈ s, survival a k (x i)) ∧
      (∀ t : ℝ, 0 ≤ t → Weibull μ a k
        (fun ω => driver (marks a k U) (t + 1) ω - driver (marks a k U) t ω)) ∧
      (∃ V : ℕ → Ω → ℝ, (∀ i, Weibull μ a k (V i)) ∧
        μ.real {ω | a < marks a k U 0 ω ∧ a < marks a k U 1 ω} ≠
          μ.real {ω | a < V 0 ω ∧ a < V 1 ω}) ∧
      (∀ (F G : ℝ → ℝ → ℝ) (x₀ : ℝ) (φ : ℕ → ℝ → ℝ → ℝ),
        SolvesDrift F φ → (∀ t, Measurable (G t)) →
          ∃ X, JumpSolution F G x₀ (marks a k U) X)) ∧
    (∀ (ℱ : ℝ → MeasurableSpace Ω) (W : ℝ → Ω → ℝ),
      Monotone ℱ → (∀ s, ℱ s ≤ mΩ) → (∀ t, Integrable (W t) μ) →
      (∀ (s t : ℝ), s < t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
        (∫ ω in A, W t ω - W s ω ∂μ) = 0) →
      ∀ Y : Ω → ℝ, Weibull μ a k Y → ¬ IntegralLimit μ ℱ W Y) ∧
    (∀ Y Z : Ω → ℝ, Weibull μ a k Y → Weibull μ a k Z →
      (∀ x : ℝ, 0 ≤ x →
        μ.real {ω | Y ω ≤ x ∧ Z ω ≤ x} = μ.real {ω | Y ω ≤ x} * μ.real {ω | Z ω ≤ x}) →
      ∀ b : ℝ, 0 < b → ¬ Weibull μ b k (fun ω => Y ω + Z ω)) ∧
    (∀ Y : ℕ → Ω → ℝ, (∀ i, Weibull μ a k (Y i)) → ∀ M : ℝ, 0 < M →
      Tendsto (fun n => μ.real {ω | euler Y n ω ≤ M}) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_285000
