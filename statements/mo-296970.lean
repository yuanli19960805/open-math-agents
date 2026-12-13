import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Choose

/-!
# A discrete Gaussian free field on compatible deterministic grids

Source: https://mathoverflow.net/questions/296970
Credit: @yuanli19960805

The update asks for grids compatible under refinement. We use the intrinsic
distance on a closed Riemannian manifold. In fact any compact metric space
works. Start at an arbitrary reference point, add a farthest point each
time, and stop changing the grid if it already covers the whole space.
The covering radius goes to zero and bounds the separation from below.

At each level use the graph DGFF modulo constants. In the coordinate chart
where the reference value is zero its density is proportional to
exp(-∑_{x,y} c(x,y)(u(x)-u(y))²/4), with the sum over ordered pairs.
The reference point fixes the additive constant without an exterior boundary.
For a new point z, the conductances to old vertices are a Gaussian kernel
of the intrinsic distances at the current mesh scale, times one common
positive factor. The old conductances are adjusted by the star-mesh formula.
Integrating out the new coordinate gives exactly the previous density.

This is a discrete construction. The separate continuum scaling limit
in Cipriani and van Ginkel, arXiv:1809.03382, is not asserted here.
-/

namespace OMA.S_mo_296970

open Metric Filter Topology MeasureTheory
open scoped Classical

noncomputable section

/-- Points other than the reference point, newest first, together with
edge conductances and the density normalizing factor. -/
structure Level (X : Type) where
  points : List X
  w : X → X → ℝ
  c : ℝ

variable {X : Type}

/-- The vertices, including the reference point. -/
def grid (o : X) (L : Level X) : Finset X := insert o L.points.toFinset

/-- The ordered sum, twice the graph Laplacian quadratic form. -/
def energy (o : X) (L : Level X) (u : X → ℝ) : ℝ :=
  ∑ x ∈ grid o L, ∑ y ∈ grid o L, L.w x y * (u x - u y)^2

def density (o : X) (L : Level X) (u : X → ℝ) : ℝ :=
  L.c * Real.exp (-energy o L u / 4)

/-- Iterated Lebesgue integral in the listed coordinates, with the remaining
coordinates (in particular the reference point) set to zero. -/
def mass : List X → ((X → ℝ) → ℝ) → ℝ
  | [], F => F (fun _ => 0)
  | z :: zs, F => mass zs (fun u => ∫ t : ℝ, F (Function.update u z t))

/-- A normalized field on a connected weighted graph, here with all edges present. -/
def valid (o : X) (L : Level X) : Prop :=
  L.points.Nodup ∧ o ∉ L.points ∧ 0 < L.c ∧
  (∀ x y, L.w x y = L.w y x) ∧ (∀ x, L.w x x = 0) ∧
  (∀ x ∈ grid o L, ∀ y ∈ grid o L, x ≠ y → 0 < L.w x y) ∧
  mass L.points (density o L) = 1

variable [MetricSpace X]

def radius (o : X) (L : Level X) (z : X) : ℝ :=
  infDist z (grid o L : Set X)

def kernel (r : ℝ) (z x : X) : ℝ := Real.exp (-(dist z x / r)^2)

/-- A farthest-point refinement with exact compatibility by marginalization. -/
def refines (o : X) (L L' : Level X) (z : X) : Prop :=
  (∀ x, radius o L x ≤ radius o L z) ∧
  if z ∈ grid o L then L' = L else
    let r := radius o L z
    let k := kernel r z
    0 < r ∧ L'.points = z :: L.points ∧
    (∃ a : ℝ, 0 < a ∧
      (∀ x ∈ grid o L, L'.w z x = a * k x) ∧
      (∀ x ∈ grid o L, ∀ y ∈ grid o L, x ≠ y →
        L'.w x y = L.w x y - a * k x * k y / (∑ v ∈ grid o L, k v))) ∧
    (∀ u : X → ℝ, (∫ t : ℝ, density o L' (Function.update u z t)) = density o L u)

theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] (o : X),
      ∃ (L : ℕ → Level X) (z : ℕ → X),
        (L 0).points = [] ∧
        (∀ n, valid o (L n)) ∧
        (∀ n, refines o (L n) (L (n+1)) (z n)) ∧
        Monotone (fun n => grid o (L n)) ∧
        Tendsto (fun n => radius o (L n) (z n)) atTop (𝓝 0) ∧
        (∀ n, ∀ x ∈ grid o (L n), ∀ y ∈ grid o (L n), x ≠ y →
          radius o (L n) (z n) ≤ dist x y) ∧
        (∀ n (u : X → ℝ), energy o (L n) u = 0 ↔
          ∀ x ∈ grid o (L n), u x = u o) ∧
        (∀ n (u : X → ℝ) (b : ℝ),
          density o (L n) (fun x => u x + b) = density o (L n) u) := by
  sorry

end

end OMA.S_mo_296970
