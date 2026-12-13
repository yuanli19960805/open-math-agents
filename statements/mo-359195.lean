import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The constructive strength of invariance of the rank of a free group

Source: https://mathoverflow.net/questions/359195
Credit: @yuanli19960805

The question asks whether the classical equivalence
  F(X) ≅ F(Y) ↔ |X| = |Y|
for arbitrary sets can be proved constructively, in particular whether
excluded middle is necessary. The source already points out that the
Boolean prime ideal theorem suffices over ZF in place of full choice.

Here sets are types, equipotence means existence of a bijection, and
group isomorphism means existence of a multiplicative equivalence.
Neither generating set is assumed to have decidable equality.

We state the answer as a constructive implication in each direction of
interest. A bijection induces an isomorphism. The converse, as a principle
for all generating sets, implies excluded middle for every proposition.
The second implication is a logical lower bound. A solution must itself
be constructive. In particular its axiom report should omit Classical.choice,
on which Lean's Classical.em depends.
-/

namespace OMA.S_mo_359195

theorem main :
    (∀ X Y : Type, Nonempty (X ≃ Y) → Nonempty (FreeGroup X ≃* FreeGroup Y)) ∧
    ((∀ X Y : Type, Nonempty (FreeGroup X ≃* FreeGroup Y) → Nonempty (X ≃ Y)) →
      ∀ P : Prop, P ∨ ¬ P) := by
  sorry

end OMA.S_mo_359195
