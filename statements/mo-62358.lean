import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Legendre function types 2 and 3

Source: https://mathoverflow.net/questions/62358
Question by OMF (CC BY-SA).
Credit: @yuanli19960805

The type selects a branch convention. We use the principal powers in the
mpmath definitions of legenp and legenq, with false for type 2 and true for
type 3. See https://mpmath.org/doc/current/functions/orthogonal.html#legenp.
The P formula uses the regularized Gauss series in its open disk. The Q formula
is the connection formula for nonintegral order away from gamma poles.

The prefactor relation also holds outside this disk, independently of the
common analytic continuation of the hypergeometric factor. The last assertion
addresses the differential equation locally on an open set where the phase
is constant.
-/

namespace OMA.S_mo_62358

open Complex
noncomputable section

/-- The principal logarithm includes +π and excludes −π. -/
def side (z : ℂ) : ℂ :=
  if 0 < z.im ∨ z.im = 0 ∧ z.re < 1 then -1 else 1

def phase (s μ : ℂ) : ℂ := exp (s * μ * Real.pi * I / 2)

def prefactor (third : Bool) (μ z : ℂ) : ℂ :=
  (1 + z) ^ (μ / 2) * (if third then z - 1 else 1 - z) ^ (-(μ / 2))

def P (third : Bool) (ν μ z : ℂ) : ℂ :=
  prefactor third μ z * regularizedGaussHGFun (-ν) (ν + 1) (1 - μ) ((1 - z) / 2)

def Q (third : Bool) (ν μ z : ℂ) : ℂ :=
  let r := Gamma (ν + μ + 1) / Gamma (ν - μ + 1)
  let d := (Real.pi : ℂ) / (2 * sin (μ * Real.pi))
  if third then
    d * exp (μ * Real.pi * I) * (P true ν μ z - r * P true ν (-μ) z)
  else
    d * (cos (μ * Real.pi) * P false ν μ z - r * P false ν (-μ) z)

/-- Common disk of convergence with both singular endpoints excluded. -/
def region (z : ℂ) : Prop := z ≠ 1 ∧ ‖1 - z‖ < 2

def generated (U : Set ℂ) (p q f : ℂ → ℂ) : Prop :=
  ∃ a b : ℂ, ∀ z ∈ U, f z = a * p z + b * q z

/-- The associated Legendre equation with first and second derivatives g and h. -/
def solves (ν μ : ℂ) (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ g h : ℂ → ℂ, ∀ z ∈ U, HasDerivAt f (g z) z ∧ HasDerivAt g (h z) z ∧
    (1 - z ^ 2) * h z - 2 * z * g z + (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * f z = 0

theorem main :
    (∀ μ z : ℂ, z ≠ 1 →
      prefactor true μ z = phase (side z) μ * prefactor false μ z) ∧
    (∀ ν μ z : ℂ, region z → P true ν μ z = phase (side z) μ * P false ν μ z) ∧
    (∀ ν μ z : ℂ, sin (μ * Real.pi) ≠ 0 → region z →
      (P true ν μ z = P false ν μ z ↔ P false ν μ z = 0)) ∧
    (∀ μ : ℂ, sin (μ * Real.pi) ≠ 0 →
      P false 0 μ 0 = (Gamma (1 - μ))⁻¹ ∧ P true 0 μ 0 ≠ P false 0 μ 0) ∧
    (∀ ν μ : ℂ, sin (μ * Real.pi) ≠ 0 →
      (∀ m : ℕ, ν + μ + 1 ≠ -m) → (∀ m : ℕ, ν - μ + 1 ≠ -m) →
      (∀ z : ℂ, region z →
        Q true ν μ z = exp (μ * Real.pi * I) / phase (side z) μ *
          (Q false ν μ z + side z * Real.pi * I / 2 * P false ν μ z)) ∧
      ∀ (U : Set ℂ) (s : ℂ), IsOpen U → (∀ z ∈ U, region z ∧ side z = s) →
        (∀ f, generated U (P false ν μ) (Q false ν μ) f ↔
          generated U (P true ν μ) (Q true ν μ) f) ∧
        ((solves ν μ U (P false ν μ) ∧ solves ν μ U (Q false ν μ)) ↔
          (solves ν μ U (P true ν μ) ∧ solves ν μ U (Q true ν μ)))) := by
  sorry

end

end OMA.S_mo_62358
