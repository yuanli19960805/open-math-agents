import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.UnitInterval

/-!
# A space-filling curve on the upper hemisphere

Source: https://mathoverflow.net/questions/388588 (FlashDD)
Credit: @yuanli19960805

The request allows a Hilbert curve or a similar space-filling curve.
Here a continuous surjection from the closed unit interval fills the
square, and an explicit map sends any such curve onto the hemisphere.

For the additional spacing goal we bound distortion above and below by
fixed constants, uniformly up to the pole and equator. Distances are
the maximum absolute coordinate differences in the plane and in ambient
three-space. These metrics are equivalent to Euclidean distance with
factors at most √2 and √3, respectively.
-/

namespace OMA.S_mo_388588

abbrev Axis := Set.Icc (-1 : ℝ) 1
abbrev Square := Axis × Axis
abbrev Hemisphere := {v : ℝ × ℝ × ℝ //
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1 ∧ 0 ≤ v.2.2}

/-- Lift the square to the four triangular faces of a pyramid and project
radially from the origin. -/
noncomputable def project (u : Square) : ℝ × ℝ × ℝ :=
  let x := u.1.val
  let y := u.2.val
  let z := 1 - max |x| |y|
  let r := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  (x / r, y / r, z / r)

theorem main :
    (∃ c : unitInterval → Square, Continuous c ∧ Function.Surjective c) ∧
    ∃ F : Square → Hemisphere,
      (∀ u, (F u).val = project u) ∧ Continuous F ∧ Function.Surjective F ∧
      (∀ u v : Square,
        dist u v ≤ 6 * dist (F u) (F v) ∧ dist (F u) (F v) ≤ 14 * dist u v) ∧
      ∀ c : unitInterval → Square, Continuous c → Function.Surjective c →
        Continuous (F ∘ c) ∧ Function.Surjective (F ∘ c) := by
  sorry

end OMA.S_mo_388588
