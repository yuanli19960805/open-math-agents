import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Can a left module over a left bialgebroid be made a right module?

Source: https://mathoverflow.net/questions/289296
Credit: @yuanli19960805
Reference for definitions: Hermann, arXiv:1403.3597, Definitions 6.2.4 and 6.2.7.
The discussion on MathOverflow suggests looking at natural conversions.

We give a negative answer even if no naturality or base compatibility is
required. There is a left bialgebroid whose canonical left module on the
base admits no unital right action whatsoever on the same additive group.
A right action is a left action of the opposite ring. We also characterize
conversions that preserve the underlying additive groups and maps.

For this negative answer it suffices to exhibit a left bialgebroid over a
commutative base, with equal source and target s. The formula r • b = s(r)b
then gives both base actions on the coring. We use ground ring ℤ. A coproduct
is presented by finite lists of simple tensors. Equality of tensors means
equality against every balanced biadditive map into an additive group, by
the universal property of tensor products. The same convention with
triadditive maps expresses coassociativity.
-/

namespace OMA.S_mo_289296

/-- A functor on modules, leaving the underlying additive groups and maps unchanged. -/
def CanTurn (B : Type) [Ring B] : Prop :=
  ∃ T : ∀ (M : Type) [AddCommGroup M] [Module B M], Module Bᵐᵒᵖ M,
    ∀ (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module B M] [Module B N]
      (f : M →ₗ[B] N) (b : Bᵐᵒᵖ) (m : M),
      letI := T M
      letI := T N
      f (b • m) = b • f m

/-- Left bialgebroid in the equal-source-and-target case. The clauses in order
are the counit character and base linearity, the two counit identities,
coassociativity, additivity and base linearity of the coproduct, preservation
of the unit, the Takeuchi condition and factorwise multiplicativity. -/
def IsLeftBialgebroid {R B : Type} [CommRing R] [Ring B]
    (s : R →+* B) (ε : B →+ R) (Δ : B → List (B × B)) : Prop :=
  ε 1 = 1 ∧
  (∀ b c, ε (b * c) = ε (b * s (ε c))) ∧
  (∀ r b, ε (s r * b) = r * ε b) ∧
  (∀ b, ((Δ b).map fun p => s (ε p.1) * p.2).sum = b ∧
         ((Δ b).map fun p => s (ε p.2) * p.1).sum = b) ∧
  (∀ (C : Type) [AddCommGroup C] (g : B →+ B →+ B →+ C),
    (∀ r a b c, g (s r * a) b c = g a (s r * b) c) →
    (∀ r a b c, g a (s r * b) c = g a b (s r * c)) →
    ∀ b, ((Δ b).map fun p => ((Δ p.1).map fun q => g q.1 q.2 p.2).sum).sum =
         ((Δ b).map fun p => ((Δ p.2).map fun q => g p.1 q.1 q.2).sum).sum) ∧
  (∀ (C : Type) [AddCommGroup C] (f : B →+ B →+ C),
    (∀ r a b, f (s r * a) b = f a (s r * b)) →
    let eval := fun b => ((Δ b).map fun p => f p.1 p.2).sum
    (∀ b c, eval (b + c) = eval b + eval c) ∧
    (∀ r b, eval (s r * b) = ((Δ b).map fun p => f (s r * p.1) p.2).sum) ∧
    eval 1 = f 1 1 ∧
    (∀ b r, ((Δ b).map fun p => f (p.1 * s r) p.2).sum =
            ((Δ b).map fun p => f p.1 (p.2 * s r)).sum) ∧
    (∀ b c, eval (b * c) =
      ((Δ b).map fun p => ((Δ c).map fun q => f (p.1 * q.1) (p.2 * q.2)).sum).sum))

theorem main :
    (∀ (B : Type) [Ring B], CanTurn B ↔ Nonempty (Bᵐᵒᵖ →+* B)) ∧
    ∃ (R B : Type) (_ : CommRing R) (_ : Ring B)
      (s : R →+* B) (ε : B →+ R) (Δ : B → List (B × B)),
      IsLeftBialgebroid s ε Δ ∧
      (∃ _ : Module B R, ∀ (b : B) (r : R), b • r = ε (b * s r)) ∧
      ¬ Nonempty (Module Bᵐᵒᵖ R) := by
  sorry

end OMA.S_mo_289296
