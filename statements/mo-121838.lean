import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# The regular right module and free algebras for PROPs

Source: https://mathoverflow.net/questions/121838
Credit: @yuanli19960805
For the interpretation by generators and relations see Samuele Giraudo,
https://mathoverflow.net/a/122073 and M. Markl, Operads and PROPs,
Handbook of Algebra 5 (2008), 87–140.

For a linear PROP P, vertical composition gives a linear category on
arities. The regular right module in output arity n is P(-,n) with the
action by substitution. It is free on the identity in arity n. We prove
this for every linear category, since horizontal juxtaposition is not
needed for this universal property.

An algebra over a PROP on a single vector space is a different question.
Already the PROP presented by a single coassociative operation 1 → 2
has no free algebra on one generator. Its representations are exactly
vector spaces equipped with a coassociative linear map V → V ⊗ V.
A free algebra on one generator g would allow any vector of any such
representation as the image of g under a unique structure-preserving
map. We disprove even existence using an explicit family of finite
dimensional target representations, and classify all maps between them.
-/

namespace OMA.S_mo_121838

open CategoryTheory Opposite

/-- Linearity in the operation being substituted. The right action on
each module element is already linear since the values are in ModuleCat. -/
def LinearSubstitution (K : Type) [Field K] {C : Type} [Category.{0} C]
    [Preadditive C] [CategoryTheory.Linear K C] (M : Cᵒᵖ ⥤ ModuleCat.{0} K) : Prop :=
  ∀ X Y : C,
    (∀ f g : X ⟶ Y, M.map (f + g).op = M.map f.op + M.map g.op) ∧
    ∀ (r : K) (f : X ⟶ Y), M.map (r • f).op = r • M.map f.op

open scoped TensorProduct

/-- A representation on V of the PROP with one coassociative
generator of type 1 → 2, with no counit imposed. -/
def Coassoc (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (d : V →ₗ[K] V ⊗[K] V) : Prop :=
  ∀ x, TensorProduct.assoc K V V V
    (TensorProduct.map d (LinearMap.id : V →ₗ[K] V) (d x)) =
    TensorProduct.map (LinearMap.id : V →ₗ[K] V) d (d x)

/-- Morphisms must apply the same linear map to both outputs. -/
def Preserves {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (d : V →ₗ[K] V ⊗[K] V)
    (d' : W →ₗ[K] W ⊗[K] W) (f : V →ₗ[K] W) : Prop :=
  ∀ x, TensorProduct.map f f (d x) = d' (f x)

abbrev Space (K : Type) (n : ℕ) := Fin n → K

/-- A family of representations obtained by copying every basis element. -/
noncomputable def diagonal (K : Type) [Field K] (n : ℕ) :
    Space K n →ₗ[K] Space K n ⊗[K] Space K n :=
  (Pi.basisFun K (Fin n)).constr K (fun i =>
    Pi.basisFun K (Fin n) i ⊗ₜ[K] Pi.basisFun K (Fin n) i)

/-- Extend an arbitrary map of finite sets on their basis vectors. -/
noncomputable def transport (K : Type) [Field K] {n m : ℕ} (g : Fin n → Fin m) :
    Space K n →ₗ[K] Space K m :=
  (Pi.basisFun K (Fin n)).constr K (fun i => Pi.basisFun K (Fin m) (g i))

/-- The universal mapping property of a representation free on a single
vector g. This is equivalent to being free on the one-dimensional space K. -/
def FreeOnOne (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (d : V →ₗ[K] V ⊗[K] V) (g : V) : Prop :=
  Coassoc K V d ∧ ∀ (W : Type) [AddCommGroup W] [Module K W]
    (d' : W →ₗ[K] W ⊗[K] W), Coassoc K W d' →
    ∀ w : W, ∃! f : V →ₗ[K] W, Preserves d d' f ∧ f g = w

/-- A representable right module has the free universal property. In contrast,
arbitrarily large tensor ranks obstruct a free representation. -/
theorem main :
    ∀ (K : Type) [Field K],
      (∀ (C : Type) [Category.{0} C] [Preadditive C] [CategoryTheory.Linear K C] (X : C),
        LinearSubstitution K ((linearYoneda K C).obj X) ∧
        ∀ (M : Cᵒᵖ ⥤ ModuleCat.{0} K), LinearSubstitution K M →
          ∀ u : M.obj (op X),
            ∃! φ : (linearYoneda K C).obj X ⟶ M, φ.app (op X) (𝟙 X) = u) ∧
      (∀ n, Coassoc K (Space K n) (diagonal K n)) ∧
      (∀ n m (g : Fin n → Fin m),
        Preserves (diagonal K n) (diagonal K m) (transport K g)) ∧
      (∀ n m (f : Space K n →ₗ[K] Space K m),
        Preserves (diagonal K n) (diagonal K m) f ↔
          ∀ i, f (Pi.basisFun K (Fin n) i) = 0 ∨
            ∃ j, f (Pi.basisFun K (Fin n) i) = Pi.basisFun K (Fin m) j) ∧
      ∀ (V : Type) [AddCommGroup V] [Module K V] (d : V →ₗ[K] V ⊗[K] V) (g : V),
        ¬ FreeOnOne K V d g ∧
        ∃ n : ℕ, ∀ f : V →ₗ[K] Space K n,
          Preserves d (diagonal K n) f → f g ≠ ∑ i, Pi.basisFun K (Fin n) i := by
  sorry

end OMA.S_mo_121838
