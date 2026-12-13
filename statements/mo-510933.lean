import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Asymmetric power sums with signs and unequal cardinalities

Source: https://mathoverflow.net/questions/510933
Credit: @yuanli19960805
The earlier statement by @zarnab222-dev concerned the numerical example in the question
(https://github.com/lefttosolve2/open-math-agents/pull/101124).
For the sign observation see Tito Piezas III, https://mathoverflow.net/a/511023.
For the positive term-count conjecture see Lander, Parkin and Selfridge,
*A survey of equal sums of like powers* (1967), https://doi.org/10.1090/S0025-5718-1967-0222008-0.
For background on simultaneous equal powers see Raghavendran and Narayanan,
https://doi.org/10.3390/math7030227.

The two summands of Slots index the n left and n-1 right terms. Moving
everything to the left, we forbid zero bases and every pair of opposite
contributions. This excludes equal powers on opposite sides and internal
cancellation of signed odd powers. Repetitions of a term with the same
sign are allowed. The construction below actually gives all distinct
positive bases and equal power sums simultaneously from 1 through k.
Writing T = k(k+1)/2, this holds for some n ≤ T+1 and for every n > T².

Even exponents keep the given split. For odd exponents every repartition
of exactly the same number of slots into two positive sums is allowed.
Consequently k ≥ 2n would force a counterexample to the positive LPS
bound. This answers the question about signs without asserting that the
conjecture holds. The sufficient range for existence is not claimed sharp.
-/

namespace OMA.S_mo_510933

open Finset

noncomputable section

abbrev Slots (n : ℕ) := Fin n ⊕ Fin (n - 1)

def givenSplit {n : ℕ} : Slots n → Bool := Sum.elim (fun _ => true) (fun _ => false)

/-- A true slot contributes on the left and a false slot on the right. -/
def term {ι : Type} (k : ℕ) (side : ι → Bool) (x : ι → ℤ) (i : ι) : ℤ :=
  if side i then x i ^ k else -(x i ^ k)

def equation {ι : Type} [Fintype ι] (k : ℕ) (side : ι → Bool) (x : ι → ℤ) : Prop :=
  (∀ i, x i ≠ 0) ∧ (∑ i, term k side x i) = 0 ∧
    ∀ i j, term k side x i + term k side x j ≠ 0

def positive {ι : Type} [Fintype ι] (k : ℕ) (side : ι → Bool) : Prop :=
  ∃ x : ι → ℤ, (∀ i, 0 < x i) ∧ equation k side x

def signed (k n : ℕ) : Prop := ∃ x : Slots n → ℤ, equation k givenSplit x

/-- The positive Lander–Parkin–Selfridge term-count bound at exponent k. -/
def lps (k : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (side : ι → Bool),
    positive k side → k ≤ Fintype.card ι

theorem main :
    (∀ k n : ℕ, 2 ≤ k → 2 ≤ n →
      (Even k → (signed k n ↔ positive k (@givenSplit n))) ∧
      (Odd k → (signed k n ↔ ∃ side : Slots n → Bool, positive k side)) ∧
      (2*n ≤ k → signed k n → ¬ lps k)) ∧
    (∀ k : ℕ, 2 ≤ k → ∃ n : ℕ, 2 ≤ n ∧ n ≤ k*(k+1)/2 + 1 ∧
      ∃ x : Slots n → ℤ, Function.Injective x ∧ (∀ i, 0 < x i) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ k → equation j givenSplit x) ∧
    (∀ k n : ℕ, 2 ≤ k → (k*(k+1)/2)^2 < n →
      ∃ x : Slots n → ℤ, Function.Injective x ∧ (∀ i, 0 < x i) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ k → equation j givenSplit x) := by
  sorry

end

end OMA.S_mo_510933
