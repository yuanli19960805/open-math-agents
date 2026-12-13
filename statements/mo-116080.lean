import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Deriving the left action in the four-dimensional calculus on quantum SL₂

Source: https://mathoverflow.net/questions/116080
Credit: @yuanli19960805
Xavier Gomez and Shahn Majid, https://arxiv.org/abs/math/0110323, §§2–3.
See also @AndrewG179's proposed formulation of the displayed action and
the commutation test https://github.com/lefttosolve2/open-math-agents/pull/169635.

In §2, b takes e_b to q μ e_d. The question has μ e_d. We derive the
coefficient and the mixing term in a simultaneously by leaving them free.
We work on the ordered basis (e_a,e_b,e_c,e_d) over any field, in particular
over ℂ. As the question concerns the action, we check it by the complete
presentation of the algebra. The coaction of §2 is not needed for this test.
The two determinant identities imply da - ad = q μ bc, since q μ = q - q⁻¹.
-/

namespace OMA.S_mo_116080

noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def mu (q : K) := 1 - q⁻¹ ^ 2

variable (e : Module.Basis (Fin 4) K V) (q : K)

/-- The coefficient α of e_d in a acting on e_a is to be determined. -/
def actA (α : K) : Module.End K V :=
  e.constr K ![q • e 0 + α • e 3, e 1, e 2, q⁻¹ • e 3]

/-- The coefficient β of e_d in b acting on e_b is to be determined. -/
def actB (β : K) : Module.End K V :=
  e.constr K ![mu q • e 2, β • e 3, 0, 0]

def actC : Module.End K V :=
  e.constr K ![mu q • e 1, 0, (q * mu q) • e 3, 0]

def actD : Module.End K V :=
  e.constr K ![q⁻¹ • e 0, e 1, e 2, q • e 3]

/-- The defining equations for the generator actions on a left module. -/
def LeftAction (α β : K) : Prop :=
  let a := actA e q α
  let b := actB e q β
  let c := actC e q
  let d := actD e q
  b * a = q • (a * b) ∧ c * a = q • (a * c) ∧
  d * b = q • (b * d) ∧ d * c = q • (c * d) ∧
  c * b = b * c ∧ a * d = 1 + q⁻¹ • (b * c) ∧ d * a = 1 + q • (b * c)

/-- The extra relations for the reduced quantum group in §3. -/
def Reduced (r : ℕ) : Prop :=
  (actA e q (q * mu q ^ 2)) ^ r = 1 ∧ (actD e q) ^ r = 1 ∧
  (actB e q (q * mu q)) ^ r = 0 ∧ (actC e q) ^ r = 0

/-- Exact coefficient test, uniqueness away from q² = 1, obstruction to
the transcription in the question, and validity of the corrected table
including all root-of-unity reductions. -/
theorem main :
    ∀ (F W : Type) [Field F] [AddCommGroup W] [Module F W]
      (v : Module.Basis (Fin 4) F W) (t : F), t ≠ 0 →
      (∀ α β, LeftAction v t α β ↔ α = mu t * β ∧ mu t * β = t * mu t ^ 2) ∧
      (t ^ 2 ≠ 1 → ∀ α β, LeftAction v t α β → α = t * mu t ^ 2 ∧ β = t * mu t) ∧
      (LeftAction v t (t * mu t ^ 2) (mu t) ↔ t ^ 2 = 1) ∧
      LeftAction v t (t * mu t ^ 2) (t * mu t) ∧
      ∀ r : ℕ, 2 ≤ r → t ^ r = 1 → Reduced v t r := by
  sorry

end
end OMA.S_mo_116080
