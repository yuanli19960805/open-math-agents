import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# A two-state quadratic regulator as the control penalty vanishes

Source: https://mathoverflow.net/questions/123415
Question by bob on MathOverflow, CC BY-SA.
Credit: @yuanli19960805

The scalar input and the second state coordinate as output specify a
single-input, single-output realization. We use "minimal" in its standard
sense of controllable and observable for this output. The limit is pointwise
at each fixed t ≥ 0, with the initial value specified separately.
-/

namespace OMA.S_mo_123415

open Filter MeasureTheory

/-- The state matrix has rows (a,b) and (c,d). The input column is (p,q). -/
structure Plant where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  p : ℝ
  q : ℝ

/-- The determinants of [B,AB] and of the observability matrix for
the output x₂ are both nonzero. -/
def Minimal (P : Plant) : Prop :=
  P.p * (P.c * P.p + P.d * P.q) - P.q * (P.a * P.p + P.b * P.q) ≠ 0 ∧ P.c ≠ 0

/-- x and y denote x₁ and x₂. J accumulates the running cost. -/
structure Motion where
  x : ℝ → ℝ
  y : ℝ → ℝ
  u : ℝ → ℝ
  J : ℝ → ℝ

def LocAC (f : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → AbsolutelyContinuousOnInterval f s t

/-- Dynamics and the cost integral in absolutely continuous form.
The fundamental theorem of calculus gives J(T) = ∫₀ᵀ (y²+εu²). -/
def Feasible (P : Plant) (x₀ y₀ ε : ℝ) (X : Motion) : Prop :=
  X.x 0 = x₀ ∧ X.y 0 = y₀ ∧ X.J 0 = 0 ∧ LocAC X.x ∧ LocAC X.y ∧ LocAC X.J ∧
  ∀ᵐ t : ℝ, 0 ≤ t →
    HasDerivAt X.x (P.a * X.x t + P.b * X.y t + P.p * X.u t) t ∧
    HasDerivAt X.y (P.c * X.x t + P.d * X.y t + P.q * X.u t) t ∧
    HasDerivAt X.J ((X.y t)^2 + ε * (X.u t)^2) t

/-- A finite optimal infinite-horizon cost. A competitor with infinite
cost cannot improve it. -/
def Optimal (P : Plant) (x₀ y₀ ε : ℝ) (X : Motion) : Prop :=
  Feasible P x₀ y₀ ε X ∧ ∃ j : ℝ, Tendsto X.J atTop (nhds j) ∧
    ∀ (Y : Motion) (k : ℝ), Feasible P x₀ y₀ ε Y → Tendsto Y.J atTop (nhds k) → j ≤ k

/-- For positive time the scalar input either acts on x₂ directly or
acts through x₁. In the first case one mode survives, possibly constant. -/
noncomputable def limitingState (P : Plant) (x₀ y₀ t : ℝ) : ℝ × ℝ :=
  if t = 0 then (x₀, y₀)
  else if P.q = 0 then (0, 0)
  else
    let z := P.b * P.q - P.d * P.p
    let h := P.c * P.p - P.a * P.q
    let w := (P.q * x₀ - P.p * y₀) / (z * P.q - h * P.p)
    let r := |h| / |P.q|
    let f := w * Real.exp (-r * t)
    ((z - P.p * r) * f, (h - P.q * r) * f)

theorem main :
    ∀ (P : Plant), Minimal P → ∀ x₀ y₀ : ℝ, ∀ X : ℝ → Motion,
      (∀ ε : ℝ, 0 < ε → Optimal P x₀ y₀ ε (X ε)) →
      ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun ε => ((X ε).x t, (X ε).y t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (limitingState P x₀ y₀ t)) := by
  sorry

end OMA.S_mo_123415
