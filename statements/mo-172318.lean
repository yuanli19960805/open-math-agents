import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Failure of the normalized collision average with only local kernel bounds

Source: https://mathoverflow.net/questions/172318
Credit: @yuanli19960805

We use P. Gérard, Séminaire Bourbaki 699 (1988), §§0.1, 2.1, 3.3 and 7.1.
https://www.numdam.org/item/SB_1987-1988__30__257_0/

The answer is negative in dimension one, explicitly included in §0.1.
A is the angular integral of the cross section q(V,±1) = A(V)/2. For
either sign the collision law exchanges v and w. We use the characteristic
form of the equation with cutoff δ = 1/N. The renormalizing denominator
1 + ρ in Proposition 8(iii) is in addition to the cutoff 1 + δρ.

N can run through the positive integers. The limiting kernel and datum
are both zero. The uniform bound on the *whole* integral of A implies
(2.2) uniformly, and the expanding central gap gives uniform local
boundedness and convergence. The initial data have the special Schwartz
form Gaussian times (a smooth compactly supported function plus a positive
Gaussian). The single weighted estimate includes L¹ convergence, second
moments and absolute entropy as in (3.2)–(3.3).

With the fixed test 1_[0,1](v), we give a lower bound on the multiplier
on a positive-volume box, and an L¹ lower bound growing linearly for the
tested normalized loss. It holds for the gain as well by pointwise equality.
Thus even extraction cannot yield the asserted convergence.
-/

namespace OMA.S_mo_172318

open Set MeasureTheory
open scoped ContDiff ENNReal
noncomputable section

def G (x : ℝ) := Real.exp (-(x^2))
def velocity (N : ℝ) (p : ℝ → ℝ) (v : ℝ) := p v + (1 / N^3) * G v
def f (g : ℝ → ℝ) (t x v : ℝ) := G (x - t*v) * g v

def weight (g : ℝ → ℝ) (z : ℝ × ℝ) :=
  f g 0 z.1 z.2 * (1 + z.1^2 + z.2^2 + |Real.log (f g 0 z.1 z.2)|)

def ρ (g : ℝ → ℝ) (t x : ℝ) := ∫ v, f g t x v

def rate (A g : ℝ → ℝ) (t x v : ℝ) := ∫ w, A (v-w) * f g t x w

def loss (A g : ℝ → ℝ) (t x v : ℝ) := f g t x v * rate A g t x v

def gain (A g : ℝ → ℝ) (t x v : ℝ) :=
  ∫ w, A (v-w) * (f g t x w * f g t x v)

def solves (N : ℝ) (A g : ℝ → ℝ) : Prop :=
  ∀ t x v : ℝ, gain A g t x v = loss A g t x v ∧
    HasDerivAt (fun s => f g s (x + (s-t)*v) v)
      ((gain A g t x v - loss A g t x v) / (1 + (1/N)*ρ g t x)) t

def tested (N : ℝ) (A g : ℝ → ℝ) (z : ℝ × ℝ) :=
  (∫ v in Icc (0 : ℝ) 1, loss A g z.1 z.2 v) /
    ((1 + (1/N)*ρ g z.1 z.2) * (1 + ρ g z.1 z.2))

def admissible (N C : ℝ) (A p : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧ (∀ v, 0 ≤ A v ∧ A (-v) = A v) ∧
  (∀ v, |v| ≤ N - 2 → A v = 0) ∧ (∀ v, A v ≤ 2 * N^8) ∧ (∫ v, A v) ≤ 8 ∧
  ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ (∀ v, 0 ≤ p v) ∧
  let g := velocity N p
  (∀ x v, (1 / N^3) * Real.exp (-(x^2) - v^2) ≤ f g 0 x v) ∧
  Integrable (weight g) ∧ (∫ z, weight g z) ≤ C / N

theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∃ A p : ℝ → ℝ,
      admissible N C A p ∧
      let g := velocity N p
      solves N A g ∧
      (∀ t ∈ Ioo (0 : ℝ) (1/N), ∀ x ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) (1/N^8),
        c * N^5 ≤ rate A g t x v / (1 + ρ g t x)) ∧
      ENNReal.ofReal (c^2 * N) ≤
        ∫⁻ z in (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ENNReal.ofReal |tested N A g z| := by
  sorry

end
end OMA.S_mo_172318
