import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Which elements of an abelian group can be ring identities?

Source: https://mathoverflow.net/questions/155179
Credit: @yuanli19960805
Related criterion in terms of a set and its commutant: @max-otc, PR #101281.

For an abelian group which underlies a unital ring, the answer below
characterizes every possible identity using just the additive group.
At e, evaluation of additive endomorphisms must admit two sections whose
images commute with one another. Neither section is required to be additive.
The ring multiplication need not be commutative.
-/

namespace OMA.S_mo_155179

/-- An associative unital product compatible with the given addition.
Additivity in the second variable is built into each left multiplication. -/
def Potential {A : Type*} [AddCommGroup A] (e : A) : Prop :=
  ∃ m : A → (A →+ A),
    (∀ x, m e x = x) ∧ (∀ x, m x e = x) ∧
    (∀ x y z, m (x + y) z = m x z + m y z) ∧
    (∀ x y z, m (m x y) z = m x (m y z))

/-- The criterion uses two commuting families of additive endomorphisms. -/
theorem main : ∀ (A : Type*) [AddCommGroup A], (∃ u : A, Potential u) →
    ∀ e : A, Potential e ↔
      ∃ L R : A → (A →+ A), (∀ a, L a e = a) ∧ (∀ b, R b e = b) ∧
        ∀ a b, Function.Commute (L a) (R b) := by
  sorry

end OMA.S_mo_155179
