import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cheeger inequality for the maximal eigenvalue

Source: https://mathoverflow.net/questions/176735
Question by Paul Siegel (CC BY-SA).
Credit: @yuanli19960805

We use the variational characterization mentioned in the question and give the
dual Cheeger bounds, as in Bauer, Hua and Jost, arXiv:1207.3410, Theorem 4.5.
Full cuts give the quantity Ψ from the question. Partial cuts allow the two
sides to leave out vertices, as needed to detect a bipartite component.
-/

namespace OMA.S_mo_176735

noncomputable section
open Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Each undirected edge contributes once in each direction. -/
def arcs : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.1 p.2

/-- Twice the degree-weighted squared norm. -/
def mass (x : V → ℝ) : ℝ := ∑ p ∈ arcs G, (x p.1 ^ 2 + x p.2 ^ 2)

def energy (x : V → ℝ) : ℝ := ∑ p ∈ arcs G, (x p.1 - x p.2) ^ 2

/-- Top normalized Laplacian eigenvalue in Rayleigh form. The coordinates
in the symmetric normalization are √(degree i) times x i. Isolated vertices
contribute zero, with value zero also for a graph without edges. -/
def lambdaMax : ℝ := sSup (Set.range fun x : V → ℝ => energy G x / mass G x)

/-- The signs give the two sides of the cut, and zero omits a vertex. -/
def IsCut (z : V → ℝ) : Prop := ∀ i, z i = 0 ∨ z i = 1 ∨ z i = -1

/-- Twice the number of ordered edges running between the sides. -/
def crossing (z : V → ℝ) : ℝ :=
  ∑ p ∈ arcs G, if z p.1 * z p.2 < 0 then (2 : ℝ) else 0

/-- The maximum of twice the number of crossing edges divided by the sum
of the volumes of the two sides. Zero-volume cuts receive score zero. -/
def dualCheeger : ℝ :=
  sSup {r | ∃ z : V → ℝ, IsCut z ∧ crossing G z / mass G z = r}

/-- The maximum fraction of edges cut by a bipartition of all vertices. -/
def maxCut : ℝ :=
  sSup {r | ∃ z : V → ℝ, (∀ i, z i = 1 ∨ z i = -1) ∧ crossing G z / mass G z = r}

theorem main :
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      maxCut G ≤ dualCheeger G ∧
      2 * dualCheeger G ≤ lambdaMax G ∧
      lambdaMax G ≤ 1 + Real.sqrt (1 - (1 - dualCheeger G) ^ 2) := by
  sorry

end

end OMA.S_mo_176735
