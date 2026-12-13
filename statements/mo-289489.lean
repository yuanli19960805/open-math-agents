import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Complex.Exponential

/-!
# Solving systems of polynomial and logarithmic equations on a simplex

Source: https://mathoverflow.net/questions/289489 (MathOverflow, CC BY-SA).
Credit: @yuanli19960805

The question asks for a general numerical method, asks whether logarithms can
be treated as extra polynomial variables to decide dimension, and asks for
an upper bound for the number of solutions in the zero-dimensional case.

All polynomials have arbitrary real coefficients. We work on the real simplex
in the question. We write the relation l = log u as exp l = u for u positive.
Zero-dimensional means that each real solution is isolated. We count distinct
solutions, including singular ones.

The numerical method evaluates a continuous residual on finite rational grids.
Every solution has nearby retained points on sufficiently fine grids. For small
tolerances all retained points are near solutions. The polynomial equations
with independent logarithm variables project onto all of real space, even
admitting spurious points inside the simplex.

An input-dependent upper-bound test uses the maximum number of separated
retained points. At every separation scale these counts are eventually at
most b precisely when the original system has at most b solutions. This gives
a dimension criterion and the least such bound. In dimension zero the counts
eventually equal the number of solutions in the indicated order of limits.
The test uses exact real evaluations. No uniform rate of convergence or
coefficient-independent degree bound is asserted.
-/

namespace OMA.S_mo_289489

open Filter

noncomputable section

variable {n : ℕ}

/-- The mesh step, tolerance, or separation at scale `k`. -/
def step (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- Rational grid in the closed unit cube, including the boundary. -/
def grid (n m : ℕ) : Finset (Fin n → ℝ) :=
  Finset.univ.image (fun a : Fin n → Fin (m + 2) =>
    fun i => ((a i).val : ℝ) / ((m : ℝ) + 1))

/-- Retain points with residual less than the specified tolerance. -/
def sample (F : (Fin n → ℝ) → (Fin n → ℝ)) (t m : ℕ) : Finset (Fin n → ℝ) :=
  (grid n m).filter (fun x => dist (F x) 0 < step t)

open Classical in
/-- The maximum size of a subset whose distinct points are more than `step k` apart. -/
def packing (k : ℕ) (s : Finset (Fin n → ℝ)) : ℕ :=
  (s.powerset.filter (fun a => ∀ x ∈ a, ∀ y ∈ a, x ≠ y → step k < dist x y)).sup
    Finset.card

/-- Boundedness test using only finite grids, residuals and pairwise distances. -/
def boundedSamples (F : (Fin n → ℝ) → (Fin n → ℝ)) (b : ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ t : ℕ in atTop, ∀ᶠ m : ℕ in atTop, packing k (sample F t m) ≤ b

/-- The original open real simplex, with slack coordinate `1 - ∑ i, x i`. -/
def interiorPoint (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∑ i, x i < 1

/-- The polynomial equations obtained by treating the logarithms as extra variables. -/
def lifted (P : Fin n → MvPolynomial (Fin n) ℝ) (x l : Fin n → ℝ) : Prop :=
  ∀ i, l i + MvPolynomial.eval x (P i) = 0

/-- Impose the logarithm equations via their real graphs, using the inverse exponential. -/
def solutions (P : Fin n → MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | interiorPoint x ∧ ∃ l, lifted P x l ∧
    ∀ i, Real.exp (l i) = x i / (1 - ∑ j, x j)}

/-- A continuous residual on the entire closed cube. -/
def residual (P : Fin n → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i - (1 - ∑ j, x j) * Real.exp (-(MvPolynomial.eval x (P i)))

theorem main : ∀ (n : ℕ) (P : Fin n → MvPolynomial (Fin n) ℝ),
    (∀ x, x ∈ solutions P ↔ x ∈ Set.Icc (0 : Fin n → ℝ) 1 ∧ residual P x = 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      (∀ x ∈ solutions P, ∃ y ∈ sample (residual P) t m, dist x y < ε) ∧
      (∀ x ∈ sample (residual P) t m, ∃ y ∈ solutions P, dist x y < ε)) ∧
    (∀ x, ∃ l, lifted P x l) ∧
    (0 < n → ∃ x, interiorPoint x ∧ (∃ l, lifted P x l) ∧ x ∉ solutions P) ∧
    (∀ b : ℕ, boundedSamples (residual P) b ↔
      (solutions P).Finite ∧ (solutions P).ncard ≤ b) ∧
    (IsDiscrete (solutions P) ↔ ∃ b, boundedSamples (residual P) b) ∧
    (IsDiscrete (solutions P) →
      IsLeast {b | boundedSamples (residual P) b} (solutions P).ncard ∧
      ∀ᶠ k : ℕ in atTop, ∀ᶠ t : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
        packing k (sample (residual P) t m) = (solutions P).ncard) := by
  sorry

end

end OMA.S_mo_289489
