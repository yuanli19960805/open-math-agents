import OMAStatements.S_mo_477302

-- Source: https://mathoverflow.net/questions/477302
-- Credit: @yuanli19960805
-- Inspired by NZK's H⁰-action observation at https://mathoverflow.net/a/477368.

namespace OMA.P_mo_477302

open OMA.S_mo_477302

variable (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M]

/-- Multiplicative coboundaries are factor sets. -/
private theorem boundary_factor : (boundary G M).range ≤ factors G M := by
  rintro _ ⟨t, rfl⟩ g h j
  change ((g*h) • t j * t (g*h) / t (g*h*j)) * (g • t h * t g / t (g*h)) =
    g • (h • t j * t h / t (h*j)) * (g • t (h*j) * t g / t (g*(h*j)))
  rw [mul_assoc, smul_div', smul_mul', mul_smul, div_mul_div_comm,
    div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  ac_rfl

private theorem class_eq (c d : factors G M) :
    cls G M c = cls G M d ↔
      ∃ t : G → M, ∀ g h : G, c.val (g,h) / d.val (g,h) = g • t h * t g / t (g*h) := by
  unfold cls
  rw [Additive.ofMul.injective.eq_iff]
  change ((c : factors G M ⧸ boundaries G M) = d) ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  change (∃ t, boundary G M t = (c / d).val) ↔ _
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, fun g h => (congrFun ht (g,h)).symm⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, funext fun p => (ht p.1 p.2).symm⟩

private theorem class_zpow (d : factors G M) (r : ℤ) :
    cls G M (d ^ r) = r • cls G M d := by
  rw [cls, map_zpow, ofMul_zpow, cls]

variable {A : Type} [AddCommGroup A] {n : ℕ} [NeZero n]

/-- The formula uses the original additive group operation only. -/
private def product (e : A ≃+ ZMod n) : A →+ A →+ A where
  toFun x :=
    { toFun := fun y => (e x).val • y
      map_zero' := smul_zero _
      map_add' := fun _ _ => smul_add _ _ _ }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    change (e 0).val • y = 0
    simp
  map_add' x z := by
    apply AddMonoidHom.ext
    intro y
    apply e.injective
    change e ((e (x + z)).val • y) = e ((e x).val • y + (e z).val • y)
    simp only [map_add, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, add_mul]

private theorem transport (e : A ≃+ ZMod n) (x y : A) :
    e (product e x y) = e x * e y := by
  change e ((e x).val • y) = _
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

private theorem multiple (e : A ≃+ ZMod n) (x : A) :
    (e x).val • e.symm 1 = x := by
  apply e.injective
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, e.apply_symm_apply, mul_one]

private theorem unique_product (e : A ≃+ ZMod n) (ν : A →+ A →+ A)
    (hu : ∀ y, ν (e.symm 1) y = y) : ν = product e := by
  ext x y
  calc
    ν x y = ν ((e x).val • e.symm 1) y := by rw [multiple]
    _ = (e x).val • y := by
      rw [map_nsmul]
      change (e x).val • (ν (e.symm 1) y) = _
      rw [hu]
    _ = product e x y := rfl

private theorem renormalize (e e' : A ≃+ ZMod n) (x y : A) :
    (e' x).val • y = (e' (e.symm 1)).val • product e x y := by
  have hx : e' x = e x * e' (e.symm 1) := by
    calc
      _ = e' ((e x).val • e.symm 1) := by rw [multiple]
      _ = _ := by rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  apply e.injective
  simp only [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, transport, hx]
  ac_rfl

end OMA.P_mo_477302

open OMA.S_mo_477302 OMA.P_mo_477302 in
theorem OMA.solution : type_of% @OMA.S_mo_477302.main := by
  intro G M _ _ _
  refine ⟨boundary_factor G M, class_eq G M, ?_⟩
  intro n _ e
  have power (c d : factors G M) (r : ℤ) (hr : (r : ZMod n) = e (cls G M c)) :
      product e (cls G M c) (cls G M d) = cls G M (d ^ r) := by
    apply e.injective
    rw [transport, class_zpow, map_zsmul, zsmul_eq_mul, hr]
  refine ⟨product e, fun x y => ⟨rfl, transport e x y⟩, ?_,
    unique_product e, power, ?_, renormalize e⟩
  · intro y
    apply e.injective
    rw [transport, e.apply_symm_apply, one_mul]
  · intro c c' d d' r s hcc hdd hr hs
    have eq : cls G M (d ^ r) = cls G M (d' ^ s) := by
      rw [← power c d r hr, ← power c' d' s hs, hcc, hdd]
    exact (class_eq G M _ _).mp eq
