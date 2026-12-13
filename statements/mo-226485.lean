import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Packing dimension in shrinking target dynamics

Source: https://mathoverflow.net/questions/226485
Credit: @yuanli19960805

The question asks for a natural occurrence of packing dimension outside
Kleinian groups, preferably in dynamics. Consider real observations of a
continuous dynamical system, with an exponentially shrinking target around
a given value. Which target values are hit infinitely often?

For any countable family of orbits with dense observations, the values
hit infinitely often by every orbit form a residual set of full packing
dimension but Hausdorff dimension zero. This includes a single orbit by
repetition. The continuous shift on real sequences with the zeroth
coordinate as observable supplies a concrete example.

Use the modified upper box definition of packing dimension on ℝ, following
Tricot, *Two definitions of fractional dimension*, Math. Proc. Cambridge
Philos. Soc. 91 (1982), 57–74, doi:10.1017/S0305004100059119.
For an exponent s we ask for a countable cover by sets each admitting
O(k^s) balls of radius 1/k. The constants are allowed to depend on the
piece. Taking an infimum absorbs any endpoint loss, and consecutive radii
have bounded ratio, so these scales suffice.
-/

namespace OMA.S_mo_226485

open Metric Set Filter
open scoped ENNReal

def boxBound (s : ℝ) (A : Set ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∃ (m : ℕ) (c : Fin m → ℝ),
    (m : ℝ) ≤ C * (k : ℝ)^s ∧ A ⊆ ⋃ i, closedBall (c i) (1 / (k : ℝ))

def coverExponents (E : Set ℝ) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ A : ℕ → Set ℝ, E ⊆ ⋃ j, A j ∧ ∀ j, boxBound s (A j)}

noncomputable def packingDim (E : Set ℝ) : ℝ := sInf (coverExponents E)

def targets (c : ℕ → ℕ → ℝ) : Set ℝ :=
  ⋂ j, ⋂ N, ⋃ k, eball (c j (N+k)) ((2 : ℝ≥0∞)⁻¹ ^ (N+k+1))

def shift (x : ℕ → ℝ) (i : ℕ) : ℝ := x (i+1)

theorem main :
    (Continuous shift ∧ ∃ x : ℕ → ℝ, DenseRange (fun n : ℕ => (shift^[n] x) 0)) ∧
    (∀ {X : Type} [TopologicalSpace X] (T : X → X) (f : X → ℝ) (x : ℕ → X),
      Continuous T → Continuous f →
      (∀ j, DenseRange (fun n : ℕ => f (T^[n] (x j)))) →
      let E := targets (fun j n => f (T^[n] (x j)))
      E ∈ residual ℝ ∧ packingDim E = 1 ∧ dimH E = 0) := by
  sorry

end OMA.S_mo_226485
