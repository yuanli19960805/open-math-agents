import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-!
# The Dirichlet integral, its test functions, and the region under the sinc curve

Source: https://mathoverflow.net/questions/53353
Credit: @yuanli19960805

On the positive half-line we characterize the requested tests by the
average of their cosine transform over frequencies from zero to one,
using angular frequency with no normalizing factor. The identity actually
holds on all of L¹. Smooth integrable tests attain every real value.

The integral in the title is an improper limit, since the unsigned area
is infinite. The question asks to send the region between the graph and
the axis to a disk region. The explicit maps below are continuous and onto,
with no requirement of injectivity or area preservation. We give both the
upper unit half-disk and the right half of that half-disk.
-/

namespace OMA.S_mo_53353

open Filter Topology Real MeasureTheory Set
open scoped ContDiff

noncomputable section

/-- The action of the regular distribution on tests on the positive half-line. -/
def pairing (φ : ℝ → ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), sinc x * φ x

/-- The average of the half-line cosine transform over the unit frequency band. -/
def band (φ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ x in Ioi (0 : ℝ), cos (x * t) * φ x

/-- The region between the graph and axis, including the negative lobes. -/
def region : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ min 0 (sinc p.1) ≤ p.2 ∧ p.2 ≤ max 0 (sinc p.1)}

def upper : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.1^2 + p.2^2 ≤ 1}

def foldUpper (p : ℝ × ℝ) : ℝ × ℝ := (cos p.1, |p.1 * p.2|)

def foldQuarter (p : ℝ × ℝ) : ℝ × ℝ := (|cos p.1|, |p.1 * p.2|)

theorem main :
    (∀ φ : ℝ → ℝ, IntegrableOn φ (Ioi 0) → pairing φ = band φ ∧
      ∀ ε : ℝ, 0 < ε →
        (pairing φ ∈ Ioo (π/2 - ε) (π/2 + ε) ↔ |band φ - π/2| < ε)) ∧
    (∀ c : ℝ, ∃ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Ioi 0) ∧
      IntegrableOn φ (Ioi 0) ∧ pairing φ = c) ∧
    (∀ R : ℝ, 0 < R → |(∫ x in (0 : ℝ)..R, sinc x) - π/2| ≤ 2/R) ∧
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, sinc x) atTop (𝓝 (π/2)) ∧
    ¬ IntegrableOn (fun x : ℝ => |sinc x|) (Ioi 0) ∧
    Continuous foldUpper ∧ foldUpper '' region = upper ∧
    Continuous foldQuarter ∧ foldQuarter '' region = upper ∩ {p | 0 ≤ p.1} := by
  sorry

end

end OMA.S_mo_53353
