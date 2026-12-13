import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Duality for the category of all comodules of a Hopf algebra

Source: https://mathoverflow.net/questions/353186
Credit: @yuanli19960805
Related work: @AndrewG179 proposed the unit Hopf algebra obstruction in
https://github.com/lefttosolve2/open-math-agents/pull/168099.

We treat the category of all right comodules. Over every field and for
every bialgebra, hence for every Hopf algebra, it contains a countably based comodule without a dual
on either side. We verify its coaction axioms and give the precise
linear-algebra obstruction that rules out duals.

Indeed, the forgetful functor to vector spaces preserves tensor products,
the unit and the two triangle identities. Write a coevaluation of 1 as
a finite sum of simple tensors. Contracting that sum with the evaluation
pairing gives the two identities in TrianglePair. For right duals, swap
the factors in the underlying vector spaces. The criterion below shows
that either dual must have underlying space canonically isomorphic via
evaluation to the ordinary linear dual, and the original space must be
finite dimensional. The converse in the criterion concerns vector spaces
only. It makes no claim about equivariance of the induced duality maps.
-/

namespace OMA.S_mo_353186

open scoped TensorProduct

/-- The two triangle identities written out on a presentation of the
coevaluation tensor as a finite sum of pure tensors. -/
def TrianglePair {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e : W →ₗ[k] Module.Dual k V) : Prop :=
  ∃ (n : ℕ) (v : Fin n → V) (w : Fin n → W),
    (∀ x : V, ∑ i, e (w i) x • v i = x) ∧
    (∀ y : W, ∑ i, e y (v i) • w i = y)

/-- Coassociativity and counitality for a right coaction. -/
def RightCoaction {k H V : Type} [Field k] [Ring H] [Bialgebra k H]
    [AddCommGroup V] [Module k V] (ρ : V →ₗ[k] V ⊗[k] H) : Prop :=
  (∀ v, TensorProduct.assoc k V H H (ρ.rTensor H (ρ v)) =
    (Coalgebra.comul (R := k)).lTensor V (ρ v)) ∧
  (∀ v, (Coalgebra.counit (R := k)).lTensor V (ρ v) = v ⊗ₜ[k] (1 : k))

theorem main :
    (∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V]
      [AddCommGroup W] [Module k W] (e : W →ₗ[k] Module.Dual k V),
        TrianglePair e ↔ Module.Finite k V ∧ Function.Bijective e) ∧
    (∀ (k H : Type) [Field k] [Ring H] [Bialgebra k H],
      ∃ ρ : (ℕ →₀ k) →ₗ[k] (ℕ →₀ k) ⊗[k] H,
        RightCoaction ρ ∧ (∀ v, ρ v = v ⊗ₜ[k] (1 : H)) ∧
        ∀ (W : Type) [AddCommGroup W] [Module k W]
          (e : W →ₗ[k] Module.Dual k (ℕ →₀ k)), ¬ TrianglePair e) := by
  sorry

end OMA.S_mo_353186
