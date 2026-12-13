import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Differential of the map (D, θ) ↦ D + θ*Q

Source: rfauffar, https://mathoverflow.net/questions/442241
Credit: @yuanli19960805

We give the differential in rational frames, working with dual numbers.
Let F = k(X). A rational frame for each of M and L makes the vector
space of sections defining Q and H⁰(L) subspaces U and V of F.
Write σ = θ* on F. Use the Picard identification O(D) ⊗ θ*M ≃ L
to write the divisor section as h in F in the induced frames. The
image is the projectivization of W = h σ(U) ⊆ V.

A tangent vector is a pair of deformations over k[ε] with the same
image in Pic(X)(k[ε]), equivalently with dα and dβ equal. Lift
the Picard identification, which is possible as the base is local.
Write the resulting coordinates as h + εe and σ + εδ. In particular
e incorporates the variation of the identification. Changing the
lift by 1 + εc adds c h to e, with c in k since X is proper integral.
For a section u the lift u + εb pulls back to σu + ε(δu + σb).

The following calculation works on the whole space T of pairs (e,δ)
for which the resulting first variations of sections are in V.
Restrict it to the above geometric tangent vectors. The pairs in T
need not all arise geometrically. The graph criterion is the
dual-number description of the Grassmannian tangent space Hom(W,V/W):
a lift y + εz belongs to the deformed subspace iff y ∈ W and [z] is
the image of y. We prove this for the actual product over F[ε],
uniformly in the change of lift c, and compute the unique linear map.
-/

namespace OMA.S_mo_442241

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- A tangent pair is evaluated in the function field using rational frames. -/
def variations (U V : Submodule k F) (σ : F ≃ₐ[k] F) (h : F) :
    Submodule k (F × (F →ₗ[k] F)) where
  carrier := {t | ∀ u : U, h * t.2 u + t.1 * σ u ∈ V}
  zero_mem' := by intro u; simp
  add_mem' := by
    intro t s ht hs u
    change h * (t.2 u + s.2 u) + (t.1 + s.1) * σ u ∈ V
    rw [mul_add, add_mul, add_add_add_comm]
    exact V.add_mem (ht u) (hs u)
  smul_mem' := by
    intro c t ht u
    change h * (c • t.2 u) + (c • t.1) * σ u ∈ V
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    exact V.smul_mem c (ht u)

/-- The map of spaces of sections at (D,θ). -/
def sections (U V : Submodule k F) (σ : F ≃ₐ[k] F) (h : F)
    (reg : ∀ u : U, h * σ u ∈ V) : U →ₗ[k] V :=
  (((LinearMap.mul k F h).comp σ.toLinearMap).comp U.subtype).codRestrict V reg

/-- The dual number a + εb. -/
def jet (a b : F) : DualNumber F := (a, b)

/-- Coordinates of the linear system over k[ε] after a change of the
lift of the Picard identification by 1 + εc. -/
def inFamily (U V : Submodule k F) (σ : F ≃ₐ[k] F) (h : F)
    (t : variations U V σ h) (c : k) (y z : V) : Prop :=
  ∃ u b : U, jet y.val z.val =
    jet h (t.val.1 + c • h) * jet (σ u) (t.val.2 u + σ b)

/-- The differential at (D,θ) sends h σ(u) to [h δ(u) + e σ(u)].
It describes all lifts, independently of the chosen identification. -/
theorem main :
    ∀ (k F : Type) [Field k] [Field F] [Algebra k F]
      (U V : Submodule k F) (σ : F ≃ₐ[k] F) (h : F),
      h ≠ 0 → ∀ reg : ∀ u : U, h * σ u ∈ V,
      let i := sections U V σ h reg
      let W := LinearMap.range i
      ∃! A : variations U V σ h →ₗ[k] W →ₗ[k] V ⧸ W,
        (∀ t c y z, inFamily U V σ h t c y z ↔
          ∃ hy : y ∈ W, A t ⟨y, hy⟩ = W.mkQ z) ∧
        (∀ t u, A t (i.rangeRestrict u) =
          W.mkQ ⟨h * t.val.2 u + t.val.1 * σ u, t.property u⟩) := by
  sorry

end OMA.S_mo_442241
