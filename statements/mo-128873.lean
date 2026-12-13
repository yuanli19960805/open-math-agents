import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# The Tits–Kantor–Koecher algebra of a spin factor

Source: https://mathoverflow.net/questions/128873
Credit: @yuanli19960805
Reference: N. Jacobson, Structure and Representations of Jordan Algebras,
p. 342, Exercise 1, as cited in the MathOverflow answer.

Adjoin a hyperbolic pair to the space of the spin factor. In arbitrary
dimension take the unital associative algebra spanned by the identity and
rank-one operators arising from the extended form. Its involution is the
unique adjoint in that algebra. The assertion of existence and uniqueness
uses no identification of an infinite dimensional space with its dual.

We use the centerless TKK construction with the Jordan triple product
(xy)z + (zy)x - (xz)y. Its intrinsic three-graded description is given
below. The usual linear Jordan algebra convention requires 2 to be
invertible. The last equivalence also records what happens to this
description in characteristic two, when the identity is central and skew.
-/

namespace OMA.S_mo_128873

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

abbrev Spin (F V : Type) := F × V
abbrev Space (F V : Type) := F × Spin F V × F
abbrev Mat (F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  Module.End F (Space F V)

variable (f : LinearMap.BilinForm F V)

/-- The unital spin factor product, with the scalar coordinate first. -/
def jordan (x y : Spin F V) : Spin F V :=
  (x.1 * y.1 + f x.2 y.2, x.1 • y.2 + y.1 • x.2)

def triple (x y z : Spin F V) : Spin F V :=
  jordan f (jordan f x y) z + jordan f (jordan f z y) x - jordan f (jordan f x z) y

/-- The form f orthogonally extended by a hyperbolic plane and the line of norm -1. -/
def form (u v : Space F V) : F :=
  u.1 * v.2.2 + u.2.2 * v.1 + f u.2.1.2 v.2.1.2 - u.2.1.1 * v.2.1.1

def rankOne (u v : Space F V) : Mat F V where
  toFun w := form f v w • u
  map_add' w t := by
    have h : form f v (w + t) = form f v w + form f v t := by simp [form]; ring
    rw [h, add_smul]
  map_smul' a w := by
    have h : form f v (a • w) = a * form f v w := by simp [form]; ring
    rw [h, mul_smul]; rfl

def operators : Submodule F (Mat F V) :=
  Submodule.span F (insert 1 (Set.range fun p : Space F V × Space F V => rankOne f p.1 p.2))

/-- The graph of the involution. -/
def adj (a b : Mat F V) : Prop := ∀ u v, form f (a u) v = form f u (b v)

def skew : Set (Mat F V) := {a | a ∈ operators f ∧ adj f a (-a)}

def br (a b : Mat F V) : Mat F V := a * b - b * a

def middle (X Y : Spin F V →ₗ[F] Mat F V) : Submodule F (Mat F V) :=
  Submodule.span F (Set.range fun p : Spin F V × Spin F V => br (X p.1) (Y p.2))

/-- Intrinsic centerless TKK presentation. The three summands form a direct
sum, with abelian ends, the middle spanned by mixed brackets, and the
prescribed action on the ends. By Jacobi this also determines the bracket
in the middle. Centerlessness makes the middle action faithful. -/
def TKK (K : Set (Mat F V)) : Prop :=
  ∃ X Y : Spin F V →ₗ[F] Mat F V,
    K = (↑(LinearMap.range X ⊔ middle X Y ⊔ LinearMap.range Y) : Set (Mat F V)) ∧
    (∀ x y d, d ∈ middle X Y → X x + d + Y y = 0 → x = 0 ∧ y = 0 ∧ d = 0) ∧
    (∀ x y, br (X x) (X y) = 0 ∧ br (Y x) (Y y) = 0) ∧
    (∀ x y z, br (br (X x) (Y y)) (X z) = X (triple f x y z) ∧
              br (br (X x) (Y y)) (Y z) = -Y (triple f y x z)) ∧
    (∀ a ∈ K, (∀ b ∈ K, br a b = 0) → a = 0)

theorem main : ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V]
    (f : LinearMap.BilinForm F V), f.IsSymm → f.Nondegenerate →
    (1 : Mat F V) ∈ operators f ∧
    (∀ a ∈ operators f, ∀ b ∈ operators f, a * b ∈ operators f) ∧
    (∀ a ∈ operators f, ∃! b, b ∈ operators f ∧ adj f a b) ∧
    (∀ a b, adj f a b → adj f b a) ∧
    (∀ a b c d, adj f a b → adj f c d → adj f (a * c) (d * b)) ∧
    (TKK f (skew f) ↔ (2 : F) ≠ 0) := by
  sorry

end OMA.S_mo_128873
