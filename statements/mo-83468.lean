import Mathlib.Computability.Halting
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# An undecidable family of questions about free ultrafilters

Source: https://mathoverflow.net/questions/83468
Credit: @yuanli19960805

The asker requests an example of an effective family of naturally set-theoretic
questions with undecidable theoremhood, and specifically mentions filters.
We give such a family. Given any computably enumerable collection of congruence
classes, can a free ultrafilter on the naturals contain them all? We use the
negative formulation of each question.

An index enumerates the domain of a partial recursive function. The standard
pairing of naturals codes every residue class of every modulus at least two.
A certificate for a negative answer consists of finitely many indices with
finite halting computations and a failure of simultaneous congruences on one
full period. The theorem includes undecidability for any proof predicate
that is sound on these sentences and accepts all such finite certificates.
In particular this applies to ZF or ZFC under soundness for this family.
No assumption about which individual sentences are independent is needed.
-/

namespace OMA.S_mo_83468

open Nat.Partrec Nat.Partrec.Code Filter

def modulus (i : ℕ) : ℕ := i.unpair.1 + 2

def residue (i : ℕ) : Set ℕ :=
  {x | x % modulus i = i.unpair.2 % modulus i}

/-- The ultrafilter must contain all cofinite sets as well as every listed class. -/
def extendsToFree (e : Code) : Prop :=
  ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ∧
    ∀ i : ℕ, (eval e i).Dom → residue i ∈ (U : Filter ℕ)

/-- Each computation can be checked with the indicated finite fuel. -/
def certificate (e : Code) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, ∃ t v : ℕ, v ∈ evaln t e i) ∧
    ∀ x : ℕ, x < ∏ i ∈ s, modulus i → ∃ i ∈ s, x ∉ residue i

theorem main :
    (∀ e, ¬ extendsToFree e ↔ certificate e) ∧
    (¬ ComputablePred (fun e => ¬ extendsToFree e)) ∧
    (∀ provable : Code → Prop,
      (∀ e, certificate e → provable e) →
      (∀ e, provable e → ¬ extendsToFree e) →
      ¬ ComputablePred provable) := by
  sorry

end OMA.S_mo_83468
