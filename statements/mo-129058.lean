import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact sampling from the two-dimensional Ising model

Source: https://mathoverflow.net/questions/129058 (Alin)
Credit: @yuanli19960805

The question asks for a sampling algorithm with constant nearest-neighbour
coupling and a possibly different field at every site. We use an arbitrary
finite rectangle with free boundary. A transfer matrix gives an exact
sampler by drawing one row at a time. Its transition table has size linear
in the height for fixed width and exponential in the width.

A row of Boolean values represents spins in {-1, 1}. A field b is indexed
by row and column, and only its first h rows are used. We allow any real
coupling J and inverse temperature β. Taking β = 1 absorbs the temperature
in the Hamiltonian parameters.
-/

namespace OMA.S_mo_129058

noncomputable section

abbrev Row (w : ℕ) := Fin w → Bool
abbrev Grid (h w : ℕ) := Fin h → Row w
abbrev Fields (w : ℕ) := ℕ → Fin w → ℝ

variable {h w : ℕ}

def spin (u : Bool) : ℝ := if u then 1 else -1

/-- Each horizontal edge is counted at its left site. -/
def horizontal (s : Row w) : ℝ :=
  ∑ j : Fin w, if hj : j.val + 1 < w then
    spin (s j) * spin (s ⟨j.val + 1, hj⟩) else 0

/-- Each vertical edge is counted at its lower site. -/
def vertical (a : Option (Row w)) (s : Row w) : ℝ :=
  match a with
  | none => 0
  | some r => ∑ j, spin (r j) * spin (s j)

def rowEnergy (J : ℝ) (f : Fin w → ℝ) (a : Option (Row w)) (s : Row w) : ℝ :=
  -J * (horizontal s + vertical a s) - ∑ j, f j * spin (s j)

/-- Above the first row is the specified boundary a, which is absent for
the full grid. Each later row has the preceding grid row above it. -/
def above (a : Option (Row w)) (x : Grid h w) (i : Fin h) : Option (Row w) :=
  Fin.cons (α := fun _ => Option (Row w)) a (fun j => some (x j)) i.castSucc

def hamiltonian (J : ℝ) (b : Fields w) (x : Grid h w) : ℝ :=
  ∑ i, rowEnergy J (b i.val) (above none x i) (x i)

/-- The backward messages for n remaining rows starting at row t. -/
def back (J β : ℝ) (b : Fields w) : ℕ → ℕ → Option (Row w) → ℝ
  | 0, _, _ => 1
  | n + 1, t, a =>
    ∑ s : Row w, Real.exp (-β * rowEnergy J (b t) a s) *
      back J β b n (t + 1) (some s)

/-- A categorical draw of row i conditional on the preceding row a.
All messages can be tabulated in reverse row order. -/
def transition (J β : ℝ) (b : Fields w) (i : Fin h) (a : Option (Row w))
    (s : Row w) : ℝ :=
  Real.exp (-β * rowEnergy J (b i.val) a s) *
    back J β b (h - (i.val + 1)) (i.val + 1) (some s) /
    back J β b (h - i.val) i.val a

/-- The joint mass obtained by making the conditional draws in row order. -/
def sampleMass (J β : ℝ) (b : Fields w) (x : Grid h w) : ℝ :=
  ∏ i : Fin h, transition J β b i (above none x i) (x i)

theorem main :
    ∀ (h w : ℕ) (J β : ℝ) (b : Fields w),
      Fintype.card (Fin h × Option (Row w) × Row w) = h * ((2 ^ w + 1) * 2 ^ w) ∧
      (∀ (i : Fin h) (a : Option (Row w)),
        (∀ s : Row w, 0 < transition J β b i a s) ∧
        (∑ s : Row w, transition J β b i a s) = 1) ∧
      (∑ x : Grid h w, sampleMass J β b x) = 1 ∧
      ∀ x : Grid h w, sampleMass J β b x =
        Real.exp (-β * hamiltonian J b x) /
          ∑ y : Grid h w, Real.exp (-β * hamiltonian J b y) := by
  sorry

end

end OMA.S_mo_129058
