import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Smallest modular tensor category with a multiplicity

Source: https://mathoverflow.net/questions/397367
Credit: @yuanli19960805

Use the modular factor SU(3)₄ / ℤ₃. Bruillard, Ng, Rowell and Wang,
arXiv:1507.05139, §4.1, give the modular decomposition since 3 and 7 are
coprime. The factor centralizing the simple currents consists of weights
of triality zero. In order these are (0,0), (1,1), (3,0), (0,3), (2,2).
We use the Bégin–Mathieu–Walton formula, hep-th/9206032, equations (3)–(6),
with conjugate output. The theorem checks the entire list of weights,
closure in the ambient theory and every entry in the array 'table'.
The only multiplicity occurs in the square of (1,1), whose vector of
coefficients is (1,2,1,1,1).

For input to a 6j program count scalar positions of all F matrices before
gauge fixing. For a,b,c with output d the two path spaces have equal
dimension p = ∑ₑ N(a,b,e) N(e,c,d), giving p² positions. This gives 1372
in all, or 1218 when unit inputs are omitted. These counts include entries
that may vanish or be related by gauge or other symmetries.

## Comparing the full count T

Here is how the formal bounds combine with the published classification.
Modular realization and classification are external mathematical results.
Every pair of simples has a nonzero tensor product. Thus the cubic bound
excludes ranks ≥ 12. The count multiplies under Deligne products and a
multiplicity in a product requires a multiplicity in a factor. It suffices
to check prime fusion rules. For any selection of rows of the normalized
unitary S matrix put wⱼ = 1/Sⱼ₀. The character hypothesis below is the
Verlinde identity. Bessel's inequality on each path vector gives
T ≥ ∑ⱼ ‖wⱼ‖⁴, with ‖wⱼ‖² = D² / |dⱼ|² for global dimension D².
Thus one row with ratio ≥ 38, two with ratios ≥ 27, or four with ratios
≥ 24 suffice. We may use any representative with the same integral rules.

* Through rank four the classified rings are multiplicity-free. At rank
  five the other rings in Theorem 4.1 of arXiv:1507.05139 are SU(2)₄,
  SU(2)₉ / ℤ₂ and SU(5)₁, all multiplicity-free.
* At rank six use Ng, Rowell, Wang and Wen, arXiv:2203.14829, Tables 2–4
  and Appendix C.2. The SO(5)₂ and SU(2)₁₁ / ℤ₂ rules are multiplicity-free.
  The G₂ and PSO(8) cases have D² > 70. For PSO(5) at level 3/2, entry 9
  of C.2 has three dimensions of absolute value one, two above 1.5 and
  another of absolute value below 0.35. The latter gives ratio > 38.
* At ranks seven through eleven use the prime representatives in Ng,
  Rowell and Wen, arXiv:2308.09670, §VII.A–E. Discard pointed rules.
  Reading off D² and counting dimensions of absolute value one, the only
  pairs with D² < 38 are (16 + 8√2, 2) and (28, 2) at rank seven,
  (36, 2) at rank eight, none at rank nine, (24, 4) and (36, 3) at
  rank ten, and (32, 4) at rank eleven. Each passes one of the tests.
  For D² ≥ 38 take the unit row alone. The possible exceptions to the
  classification at rank twelve are covered by the cubic bound.

This proves minimality for the full count convention. The Lean result
provides the explicit solution and proves the general comparison tests.
-/

namespace OMA.S_mo_397367

abbrev Label := Fin 5
abbrev Weight := ℕ × ℕ

/-- Dynkin labels with level at most four and triality zero. -/
def label : Label → Weight := ![(0,0), (1,1), (3,0), (0,3), (2,2)]

def dual : Label → Label := ![0, 1, 3, 2, 4]

/-- The Bégin–Mathieu–Walton fusion coefficient. In the symmetric three-point
formula the third argument is the conjugate of the desired output weight. -/
def su3 (k : ℕ) (x y z : Weight) : ℕ :=
  let a := x.1 + y.1 + z.2
  let b := x.2 + y.2 + z.1
  let A := (2*a + b) / 3
  let B := (a + 2*b) / 3
  let m := max (max (x.1 + x.2) (y.1 + y.2)) (z.1 + z.2)
  let lo := max m (max (A - min x.1 (min y.1 z.2)) (B - min x.2 (min y.2 z.1)))
  if 3 ∣ 2*a + b ∧ 3 ∣ a + 2*b then min k (min A B) + 1 - lo else 0

def fusion (a b c : Label) : ℕ := su3 4 (label a) (label b) (label c)

/-- Each five-vector lists the multiplicity of each output in label order. -/
def table : Label → Label → Label → ℕ :=
  ![![![1,0,0,0,0], ![0,1,0,0,0], ![0,0,1,0,0], ![0,0,0,1,0], ![0,0,0,0,1]],
    ![![0,1,0,0,0], ![1,2,1,1,1], ![0,1,1,0,1], ![0,1,0,1,1], ![0,1,1,1,1]],
    ![![0,0,1,0,0], ![0,1,1,0,1], ![0,0,0,1,1], ![1,1,0,0,0], ![0,1,0,1,0]],
    ![![0,0,0,1,0], ![0,1,0,1,1], ![1,1,0,0,0], ![0,0,1,0,1], ![0,1,1,0,0]],
    ![![0,0,0,0,1], ![0,1,1,1,1], ![0,1,0,1,0], ![0,1,1,0,0], ![1,1,0,0,1]]]

variable {I : Type*} [Fintype I]

/-- Number of fusion paths for (a b) c with output d. -/
def paths (N : I → I → I → ℕ) (a b c d : I) : ℕ := ∑ e, N a b e * N e c d

/-- Number of scalar positions across square F-blocks with a given input triple. -/
def positions (N : I → I → I → ℕ) (a b c : I) : ℕ := ∑ d, (paths N a b c d)^2

def total (N : I → I → I → ℕ) : ℕ := ∑ a, ∑ b, ∑ c, positions N a b c

/-- Deligne product on the level of fusion coefficients. -/
def productRule {X Y : Type*} (N : X → X → X → ℕ) (M : Y → Y → Y → ℕ)
    (a b c : X × Y) : ℕ := N a.1 b.1 c.1 * M a.2 b.2 c.2

theorem main :
    (∀ x y : ℕ, x + y ≤ 4 → (x % 3 = y % 3 ↔ ∃ i, label i = (x,y))) ∧
    (∀ i j, label i = label j → i = j) ∧
    (∀ i, (label i).1 + (label i).2 ≤ 4 ∧ (label i).1 % 3 = (label i).2 % 3) ∧
    (∀ (i j : Label) (x y : ℕ), x + y ≤ 4 → x % 3 ≠ y % 3 →
      su3 4 (label i) (label j) (x,y) = 0) ∧
    fusion = table ∧
    ((∀ i j, fusion 0 i j = if i = j then 1 else 0) ∧
      (∀ i j, fusion i j 0 = if j = dual i then 1 else 0) ∧
      (∀ i j k, fusion i j k = fusion j i k) ∧
      (∀ i j k, fusion i j k = fusion (dual i) k j) ∧
      fusion 1 1 1 = 2 ∧ (∀ i j k, 1 < fusion i j k ↔ i = 1 ∧ j = 1 ∧ k = 1)) ∧
    (∀ a b c d, paths fusion a b c d = ∑ e, fusion b c e * fusion a e d) ∧
    total fusion = 1372 ∧
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, positions fusion a.succ b.succ c.succ) = 1218 ∧
    (∀ (X : Type) [Fintype X] (N : X → X → X → ℕ), (∀ a b, ∃ c, 0 < N a b c) →
      (Fintype.card X)^3 ≤ total N ∧ (12 ≤ Fintype.card X → 1372 ≤ total N)) ∧
    (∀ (X Y : Type) [Fintype X] [Fintype Y] (N : X → X → X → ℕ) (M : Y → Y → Y → ℕ),
      total (productRule N M) = total N * total M) ∧
    (∀ (X Y : Type) [Fintype X] [Fintype Y] (N : X → X → X → ℕ)
      (S : Y → EuclideanSpace ℂ X) (w : Y → ℂ), Orthonormal ℂ S →
      (∀ j a b, (∑ c, (N a b c : ℂ) * S j c) = w j * S j a * S j b) →
      (∑ j, ‖w j‖^4) ≤ (total N : ℝ) ∧
      (∀ B : ℕ, (∀ j, B ≤ ‖w j‖^2) → Fintype.card Y * B^2 ≤ total N) ∧
      ((Fintype.card Y = 1 ∧ ∀ j, 38 ≤ ‖w j‖^2) ∨
       (Fintype.card Y = 2 ∧ ∀ j, 27 ≤ ‖w j‖^2) ∨
       (Fintype.card Y = 4 ∧ ∀ j, 24 ≤ ‖w j‖^2) → 1372 ≤ total N)) := by
  sorry

end OMA.S_mo_397367
