import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Twisted Neumann spectrum of constant-curvature Möbius strips

Source: https://mathoverflow.net/questions/509256
Credit: @yuanli19960805

We distinguish the two roles of the boundary in the question.

* An ambient great circle in an isometric embedding would be a geodesic
  of the surface. The first assertion is the corresponding curvature
  obstruction in connection coordinates on the orientation double cover.
  In the frame with first vector tangent to the x-curves, write the
  connection as α dx + β dt. The curvature form has coefficient βₓ − αₜ
  in dx ∧ dt (choose the connection sign accordingly). The seam on the
  double cover is periodic, and the geodesic boundary forces α = 0 at
  both edges. Strict positivity of curvature is then impossible.
* With the intrinsic length constraint alone, scale to R = 1. The metric
  dt² + w(t)² dx² on |t| ≤ a has identification (t,x+π) ~ (−t,x).
  Its Gaussian curvature is −w''/w. Our family has K = 1, hence scalar
  curvature 2, and w(±a) = 1, so the single boundary has length 2π.

We use the variational definition of the ground energy. Real C¹ sections
on the cover have the full orientation-line twist. Neumann conditions
are the natural boundary conditions of this unrestricted form at the
two edges. The transverse derivative is included in the energy.

The lower and upper estimates give a positive gap on every strip in
the family, with gaps arbitrarily close to zero. In particular neither
a fixed ratio nor a positive curvature-only lower bound holds.
-/

namespace OMA.S_mo_509256

open Real Function Set

noncomputable def dx (u : ℝ → ℝ → ℝ) (t x : ℝ) := deriv (u t) x
noncomputable def dt (u : ℝ → ℝ → ℝ) (t x : ℝ) := deriv (fun s => u s x) t

def Twisted (u : ℝ → ℝ → ℝ) : Prop :=
  Continuous (uncurry u) ∧ Continuous (uncurry (dx u)) ∧ Continuous (uncurry (dt u)) ∧
  (∀ t x, DifferentiableAt ℝ (u t) x) ∧
  (∀ t x, DifferentiableAt ℝ (fun s => u s x) t) ∧
  ∀ t x, u t (x+π) = -u (-t) x

noncomputable def w (a t : ℝ) := cos t / cos a

noncomputable def mass (a : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in -a..a, w a t * ∫ x in (0 : ℝ)..π, u t x ^ 2

noncomputable def energy (a : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  (∫ t in -a..a, (∫ x in (0 : ℝ)..π, dx u t x ^ 2) / w a t) +
    (∫ x in (0 : ℝ)..π, ∫ t in -a..a, w a t * dt u t x ^ 2)

noncomputable def ground (a : ℝ) : ℝ :=
  sInf {z | ∃ u : ℝ → ℝ → ℝ, Twisted u ∧ 0 < mass a u ∧ z = energy a u / mass a u}

theorem main :
    (∀ (a P : ℝ) (α β : ℝ → ℝ → ℝ), 0 < a → 0 < P →
      Continuous (uncurry (dt α)) → Continuous (uncurry (dx β)) →
      (∀ t ∈ Icc (-a) a, ∀ x ∈ Icc 0 P,
        DifferentiableAt ℝ (fun s => α s x) t ∧ DifferentiableAt ℝ (β t) x) →
      (∀ t ∈ Icc (-a) a, β t P = β t 0) →
      (∀ x ∈ Icc 0 P, α a x = 0 ∧ α (-a) x = 0) →
      ¬ (∀ t ∈ Icc (-a) a, ∀ x ∈ Icc 0 P, 0 < dx β t x - dt α t x)) ∧
    (∀ a : ℝ, 0 < a → a < π/2 →
      w a a = 1 ∧ w a (-a) = 1 ∧
      (∀ t ∈ Icc (-a) a, 0 < w a t ∧ -deriv (deriv (w a)) t / w a t = 1) ∧
      cos a ^ 2 / (2 * π^2) ≤ ground a ∧ ground a ≤ a * cos a / sin a) ∧
    (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ a < π/2 ∧ 0 < ground a ∧ ground a < ε) := by
  sorry

end OMA.S_mo_509256
