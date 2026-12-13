import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Realization spaces of polyhedra with coplanar faces

Source: https://mathoverflow.net/questions/469838
Question by M. Winter on MathOverflow, CC BY-SA.
Credit: @yuanli19960805

We use labelled vertex coordinates, without dividing by rigid motions,
as in the question. All degeneracies are permitted in the full space.
We interpret removal of total collapse as requiring the affine span of
the vertices to be three-dimensional.

The full realization space of any face system contracts to a point.
For the tetrahedron, after excluding total collapse it is disconnected.
For an explicit example that is neither simple nor simplicial, we compute
all real Zariski irreducible components of the full realization space
of a triangular prism with a tetrahedron stacked on one triangular face.

There are exactly two components. In one family the six prism vertices
are coplanar. In the other, the three joining lines pass through a common
point. We take the algebraic closures of both families. Each component
contains configurations outside the other one whose seven points
affinely span three-space. Thus neither component can be explained
solely by collapse of the whole polyhedron.
-/

namespace OMA.S_mo_469838

open Set

abbrev Pt := Fin 3 → ℝ

/-- Signed volume determinant (six times tetrahedral volume with sign). -/
noncomputable def vol (a b c : Pt) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
  a 1 * (b 0 * c 2 - b 2 * c 0) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Every face is coplanar, with lower-dimensional faces allowed. -/
def space {V : Type} (faces : Set (Set V)) : Set (V → Pt) :=
  {x | ∀ s ∈ faces, ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s,
    vol (x b - x a) (x c - x a) (x d - x a) = 0}

/-- The tetrahedron has only triangular faces. Its realizations are
unconstrained until we exclude collapse into a plane. -/
def tetra : Set (Fin 4 → Pt) :=
  {x | vol (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) ≠ 0}

/-- The seven labelled points are p i, p i + d i, and the cap vertex k.
Taking the three edge differences as coordinates is an invertible
linear change of variables. -/
structure Config where
  p : Fin 3 → Pt
  d : Fin 3 → Pt
  k : Pt

/-- The capped triangular prism has three quadrilateral faces. The
four triangular faces impose no coplanarity constraints. -/
def prism : Set Config :=
  {x | ∀ i j, vol (x.d i) (x.d j) (x.p j - x.p i) = 0}

/-- Both ends of every prism edge lie in the same affine plane. -/
def flat : Set Config :=
  {x | ∃ o u v : Pt, ∃ a b c d : Fin 3 → ℝ, ∀ i,
    x.p i = o + a i • u + b i • v ∧ x.d i = c i • u + d i • v}

/-- The three joining lines pass through one finite center. Each
pair may be collapsed. The cap vertex is free in either family. -/
def pencil : Set Config :=
  {x | ∃ o : Pt, ∃ v : Fin 3 → Pt, ∃ a b : Fin 3 → ℝ, ∀ i,
    x.p i = o + a i • v i ∧ x.d i = b i • v i}

/-- Four of the vertices already span affine three-space. -/
def spanning (x : Config) : Prop :=
  vol (x.p 1 - x.p 0) (x.p 2 - x.p 0) (x.k - x.p 0) ≠ 0

/-- The polynomial functions in the 21 scalar coordinates. -/
inductive Poly : (Config → ℝ) → Prop
  | const (a : ℝ) : Poly (fun _ => a)
  | pos (i j : Fin 3) : Poly (fun x => x.p i j)
  | dir (i j : Fin 3) : Poly (fun x => x.d i j)
  | cap (j : Fin 3) : Poly (fun x => x.k j)
  | add {f g} : Poly f → Poly g → Poly (fun x => f x + g x)
  | sub {f g} : Poly f → Poly g → Poly (fun x => f x - g x)
  | mul {f g} : Poly f → Poly g → Poly (fun x => f x * g x)

def zcl (S : Set Config) : Set Config :=
  {x | ∀ f, Poly f → (∀ y ∈ S, f y = 0) → f x = 0}

/-- Irreducibility in the real Zariski topology, expressed by
primality of the ideal of vanishing polynomials. -/
def Irred (S : Set Config) : Prop :=
  S.Nonempty ∧ ∀ f g, Poly f → Poly g → (∀ y ∈ S, f y * g y = 0) →
    (∀ y ∈ S, f y = 0) ∨ (∀ y ∈ S, g y = 0)

def Component (S C : Set Config) : Prop :=
  C ⊆ S ∧ Irred C ∧ ∀ T ⊆ S, Irred T → C ⊆ T → T ⊆ C

theorem main :
    (∀ (V : Type) (faces : Set (Set V)), ContractibleSpace (space faces)) ∧
    ¬ IsPreconnected tetra ∧
    prism = zcl flat ∪ zcl pencil ∧
    (∀ C : Set Config, Component prism C ↔ C = zcl flat ∨ C = zcl pencil) ∧
    (∃ x ∈ flat, spanning x ∧ x ∉ zcl pencil) ∧
    (∃ x ∈ pencil, spanning x ∧ x ∉ zcl flat) := by
  sorry

end OMA.S_mo_469838
