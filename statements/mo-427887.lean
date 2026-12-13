import Mathlib.Data.ENNReal.Operations
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# A minimax lower bound for sparse Gaussian regression with a mixed loss

Source: https://mathoverflow.net/questions/427887
Credit: @yuanli19960805

For arbitrary design X, MO 427887 asks for a lower bound on the minimax
expected loss α ‖error‖₂ + ‖error‖q, with particular interest in q = 1.
The proposed bound below is the supremum over two s-sparse vectors u,v of

    (α ‖u-v‖₂ + ‖u-v‖q) exp(-‖X(u-v)‖₂² / (4σ²)) / 4.

It retains the direction of the displacement through X. For instance, two
distinct sparse vectors with the same prediction force infinite worst-case
risk by scaling both vectors. No restricted eigenvalue condition is imposed.

The sample size n, dimension d and sparsity s are positive, with s ≤ d.
The norm parameter q runs over [1,∞], including the supremum norm. For
fixed X the data are represented by the response vector. An estimator is
any measurable function of the responses and an independent random seed
on an arbitrary probability space. A constant seed allows deterministic rules.
The risk uses nonnegative extended integrals so no moment condition is needed.
-/

namespace OMA.S_mo_427887

open MeasureTheory WithLp
open scoped ENNReal Classical

noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Membership in the sparsity class B₀(d,s). -/
def Sparse {d : ℕ} (s : ℕ) (w : Vec d) : Prop :=
  (Finset.univ.filter fun j => w j ≠ 0).card ≤ s

/-- Distance in the usual finite-dimensional ℓq norm. -/
def qdist {d : ℕ} (q : ℝ≥0∞) (u v : Vec d) : ℝ :=
  dist (toLp q u : PiLp q (fun _ : Fin d => ℝ)) (toLp q v)

/-- Mixed loss with the coefficient α as in the question's displayed definition. -/
def loss {d : ℕ} (q : ℝ≥0∞) (α : ℝ) (u v : Vec d) : ℝ :=
  α * qdist 2 u v + qdist q u v

/-- Product density of independent N(mᵢ,σ²) coordinates for σ ≠ 0.
The normalization √(π / (2σ²)⁻¹) equals √(2πσ²). -/
def density {n : ℕ} (σ : ℝ) (m y : Vec n) : ℝ :=
  ∏ i, Real.exp (-(2 * σ^2)⁻¹ * (y i - m i)^2) / Real.sqrt (Real.pi / (2 * σ^2)⁻¹)

/-- The prediction penalty exp(-‖a-b‖₂²/(4σ²)), with the zero-noise limit. -/
def penalty {n : ℕ} (σ : ℝ) (a b : Vec n) : ℝ :=
  if σ = 0 then (if a = b then 1 else 0)
  else Real.exp (∑ i, -(2 * σ^2)⁻¹ * (a i - b i)^2 / 2)

/-- Expected loss under independent Gaussian noise. At σ = 0 the observations
are exactly Xw. Randomization is integrated against the independent seed law μ. -/
def risk {n d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω × Vec n → Vec d) (X : Matrix (Fin n) (Fin d) ℝ)
    (σ α : ℝ) (q : ℝ≥0∞) (w : Vec d) : ℝ≥0∞ :=
  if σ = 0 then
    ∫⁻ ω, ENNReal.ofReal (loss q α (A (ω, X.mulVec w)) w) ∂μ
  else
    ∫⁻ z, ENNReal.ofReal (density σ (X.mulVec w) z.2 * loss q α (A z) w)
      ∂(μ.prod volume)

/-- Infimum over randomized estimators of the worst risk over s-sparse vectors. -/
def minimax {n d : ℕ} (s : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (σ α : ℝ) (q : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (A : Ω × Vec n → Vec d) (_ : Measurable A),
    ⨆ (w : Vec d) (_ : Sparse s w), risk μ A X σ α q w

/-- A lower bound valid for every design, including non-identifiable models. -/
theorem main :
    ∀ (n d s : ℕ), 1 ≤ n → 1 ≤ d → 1 ≤ s → s ≤ d →
    ∀ (X : Matrix (Fin n) (Fin d) ℝ) (σ α : ℝ) (q : ℝ≥0∞), 0 ≤ α → 1 ≤ q →
    (⨆ (u : Vec d) (v : Vec d) (_ : Sparse s u) (_ : Sparse s v),
      ENNReal.ofReal (penalty σ (X.mulVec u) (X.mulVec v) * loss q α u v / 4)) ≤
      minimax s X σ α q
    := by
  sorry

end

end OMA.S_mo_427887
