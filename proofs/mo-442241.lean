import OMAStatements.S_mo_442241

namespace OMA.P_mo_442241

open OMA.S_mo_442241
noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {U V : Submodule k F} {σ : F ≃ₐ[k] F} {h : F}
  {reg : ∀ u : U, h * σ u ∈ V}

/-- Multiplication by the nonzero divisor section, after applying θ*,
identifies the original space of sections with its image. -/
def identify (hh : h ≠ 0) (reg : ∀ u : U, h * σ u ∈ V) :
    U ≃ₗ[k] LinearMap.range (sections U V σ h reg) :=
  LinearEquiv.ofInjective (sections U V σ h reg) (by
    intro u v he
    have he' : h * σ u = h * σ v := congrArg Subtype.val he
    exact Subtype.ext (σ.injective (mul_left_cancel₀ hh he')))

/-- The first-order coefficient before taking the quotient. -/
def first (U V : Submodule k F) (σ : F ≃ₐ[k] F) (h : F) :
    variations U V σ h →ₗ[k] U →ₗ[k] V where
  toFun t := ((LinearMap.mul k F h).comp t.val.2 +
    (LinearMap.mul k F t.val.1).comp σ.toLinearMap).comp U.subtype |>.codRestrict V t.property
  map_add' t s := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change h * (t.val.2 u + s.val.2 u) + (t.val.1 + s.val.1) * σ u =
      h * t.val.2 u + t.val.1 * σ u + (h * s.val.2 u + s.val.1 * σ u)
    rw [mul_add, add_mul, add_add_add_comm]
  map_smul' c t := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change h * (c • t.val.2 u) + (c • t.val.1) * σ u =
      c • (h * t.val.2 u + t.val.1 * σ u)
    rw [mul_smul_comm, smul_mul_assoc, smul_add]

/-- Transport from U to W and project V to V/W. -/
def differential (hh : h ≠ 0) (reg : ∀ u : U, h * σ u ∈ V) :
    let W := LinearMap.range (sections U V σ h reg)
    variations U V σ h →ₗ[k] W →ₗ[k] V ⧸ W :=
  let W := LinearMap.range (sections U V σ h reg)
  let J := identify hh reg
  ((J.symm.toLinearMap.lcomp k (V ⧸ W)).comp
    (W.mkQ.compRight k)).comp (first U V σ h)

lemma differential_apply (hh : h ≠ 0) (reg : ∀ u : U, h * σ u ∈ V)
    (t : variations U V σ h) (u : U) :
    let i := sections U V σ h reg
    differential hh reg t (i.rangeRestrict u) = i.range.mkQ (first U V σ h t u) := by
  let J := identify hh reg
  change (sections U V σ h reg).range.mkQ (first U V σ h t (J.symm (J u))) = _
  rw [J.symm_apply_apply]

/-- A change by 1 + εc is absorbed by replacing the correction
b to a lifted section with b + c u. -/
lemma product_formula (reg : ∀ u : U, h * σ u ∈ V)
    (t : variations U V σ h) (c : k) (u b : U) :
    let i := sections U V σ h reg
    jet h (t.val.1 + c • h) * jet (σ u) (t.val.2 u + σ b) =
      jet (i u).val (first U V σ h t u + i (b + c • u)).val := by
  apply TrivSqZeroExt.ext
  · rfl
  · rw [DualNumber.snd_mul]
    change h * (t.val.2 u + σ b) + (t.val.1 + c • h) * σ u =
      (h * t.val.2 u + t.val.1 * σ u) + h * σ (b.val + c • u.val)
    rw [map_add, map_smul, mul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    exact add_add_add_comm ..

lemma family_iff (reg : ∀ u : U, h * σ u ∈ V)
    (t : variations U V σ h) (c : k) (y z : V) :
    let i := sections U V σ h reg
    inFamily U V σ h t c y z ↔
      ∃ u b : U, y = i u ∧ z = first U V σ h t u + i b := by
  constructor
  · rintro ⟨u, b, he⟩
    rw [product_formula reg] at he
    exact ⟨u, b + c • u, Subtype.ext (congrArg TrivSqZeroExt.fst he),
      Subtype.ext (congrArg TrivSqZeroExt.snd he)⟩
  · rintro ⟨u, b, rfl, rfl⟩
    refine ⟨u, b - c • u, ?_⟩
    rw [product_formula reg, sub_add_cancel]

lemma graph (hh : h ≠ 0) (reg : ∀ u : U, h * σ u ∈ V)
    (t : variations U V σ h) (c : k) (y z : V) :
    let i := sections U V σ h reg
    inFamily U V σ h t c y z ↔
      ∃ hy : y ∈ i.range, differential hh reg t ⟨y, hy⟩ = i.range.mkQ z := by
  let i := sections U V σ h reg
  refine (family_iff reg t c y z).trans ?_
  constructor
  · rintro ⟨u, b, rfl, rfl⟩
    refine ⟨⟨u, rfl⟩, ?_⟩
    change differential hh reg t (i.rangeRestrict u) =
      i.range.mkQ (first U V σ h t u + i b)
    have hz : i.range.mkQ (i b) = 0 :=
      (Submodule.Quotient.mk_eq_zero i.range).mpr ⟨b, rfl⟩
    rw [map_add, hz, add_zero]
    exact differential_apply hh reg t u
  · rintro ⟨⟨u, rfl⟩, he⟩
    change differential hh reg t (i.rangeRestrict u) = i.range.mkQ z at he
    have he' := he.symm.trans (differential_apply hh reg t u)
    obtain ⟨b, hb⟩ := (Submodule.Quotient.eq i.range).mp he'
    refine ⟨u, b, rfl, ?_⟩
    change z = first U V σ h t u + i b
    rw [hb, add_sub_cancel]

end
end OMA.P_mo_442241

open OMA.P_mo_442241

theorem OMA.solution : type_of% @OMA.S_mo_442241.main := by
  intro k F _ _ _ U V σ h hh reg
  refine ⟨differential hh reg, ⟨graph hh reg, differential_apply hh reg⟩, ?_⟩
  intro B hB
  apply LinearMap.ext
  intro t
  apply LinearMap.ext
  rintro ⟨_, ⟨u, rfl⟩⟩
  exact (hB.2 t u).trans (differential_apply hh reg t u).symm
