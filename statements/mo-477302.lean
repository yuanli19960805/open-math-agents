import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Multiplying relative Brauer classes on factor sets

Source: https://mathoverflow.net/questions/477302
Credit: @yuanli19960805
NZK's answer https://mathoverflow.net/a/477368 suggests the action of H⁰
on H². Here we give the operation on actual multiplicative 2-cocycles.

For a finite extension L/K of p-adic fields of degree n, the finite group
in question is the relative Brauer group ker(Br(K) → Br(L)). Indeed the
local invariants of the two absolute groups take values in ℚ/ℤ and
restriction multiplies the invariant by n. The relative group therefore
has an additive isomorphism e to ℤ/n sending invariant a/n to a mod n.
For L/K Galois, use H²(Gal(L/K), Lˣ). For arbitrary finite L/K the same
subgroup of Br(K) is obtained from the unramified extension of degree n,
which is Galois. See J. S. Milne, Class Field Theory, chapters III and IV.

We take the additive identification in the question as input. The result
works for any group action on an abelian coefficient group admitting such
an identification. We use the concrete inhomogeneous factor-set quotient.
The product corresponds under e to ordinary multiplication. The theorem
also gives an explicit coboundary relating the output representatives in
the sense of existence of a 1-cochain, uniqueness from the fundamental
class e⁻¹(1), and the effect of renormalizing the invariant.
-/

namespace OMA.S_mo_477302

variable (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M]

/-- Multiplicative 2-cocycles with pointwise multiplication. -/
def factors : Subgroup (G × G → M) where
  carrier := {c | ∀ g h j, c (g*h,j) * c (g,h) = g • c (h,j) * c (g,h*j)}
  one_mem' := by intro g h j; simp
  mul_mem' := by
    intro c d hc hd g h j
    simp only [Pi.mul_apply, smul_mul']
    rw [mul_mul_mul_comm (c _) (d _), hc g h j, hd g h j]
    ac_rfl
  inv_mem' := by
    intro c hc g h j
    simp only [Pi.inv_apply, smul_inv', ← mul_inv, hc g h j]

/-- Coboundary of a multiplicative 1-cochain. -/
def boundary : (G → M) →* (G × G → M) where
  toFun t p := (p.1 • t p.2 * t p.1) / t (p.1 * p.2)
  map_one' := by ext; simp
  map_mul' t u := by
    funext p
    simp only [Pi.mul_apply, smul_mul', div_mul_div_comm]
    rw [mul_mul_mul_comm (p.1 • t p.2) (p.1 • u p.2)]

def boundaries : Subgroup (factors G M) :=
  (boundary G M).range.comap (factors G M).subtype

/-- Second cohomology, with the Brauer group operation written additively. -/
abbrev Htwo := Additive (factors G M ⧸ boundaries G M)

def cls (c : factors G M) : Htwo G M :=
  Additive.ofMul (QuotientGroup.mk' (boundaries G M) c)

theorem main : ∀ (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M],
    (boundary G M).range ≤ factors G M ∧
    (∀ c d : factors G M, cls G M c = cls G M d ↔
      ∃ t : G → M, ∀ g h : G, c.val (g,h) / d.val (g,h) = g • t h * t g / t (g*h)) ∧
    ∀ (n : ℕ) [NeZero n] (e : Htwo G M ≃+ ZMod n),
      ∃ μ : Htwo G M →+ Htwo G M →+ Htwo G M,
        (∀ x y, μ x y = (e x).val • y ∧ e (μ x y) = e x * e y) ∧
        (∀ y, μ (e.symm 1) y = y) ∧
        (∀ (ν : Htwo G M →+ Htwo G M →+ Htwo G M), (∀ y, ν (e.symm 1) y = y) → ν = μ) ∧
        (∀ c d : factors G M, ∀ r : ℤ, (r : ZMod n) = e (cls G M c) →
          μ (cls G M c) (cls G M d) = cls G M (d ^ r)) ∧
        (∀ c c' d d' : factors G M, ∀ r s : ℤ,
          cls G M c = cls G M c' → cls G M d = cls G M d' →
          (r : ZMod n) = e (cls G M c) → (s : ZMod n) = e (cls G M c') →
          ∃ t : G → M, ∀ g h : G,
            (d.val (g,h)) ^ r / (d'.val (g,h)) ^ s = g • t h * t g / t (g*h)) ∧
        (∀ (e' : Htwo G M ≃+ ZMod n) (x y : Htwo G M),
          (e' x).val • y = (e' (e.symm 1)).val • μ x y) := by
  sorry

end OMA.S_mo_477302
