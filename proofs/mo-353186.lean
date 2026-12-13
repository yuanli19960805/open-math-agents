import OMAStatements.S_mo_353186

-- Source: https://mathoverflow.net/questions/353186
-- Credit: @yuanli19960805
-- Related statement by @AndrewG179 in PR #168099.

namespace OMA.P_mo_353186

open OMA.S_mo_353186
open scoped TensorProduct

private theorem criterion (k V W : Type) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e : W →ₗ[k] Module.Dual k V) :
    TrianglePair e ↔ Module.Finite k V ∧ Function.Bijective e := by
  constructor
  · rintro ⟨n, v, w, hV, hW⟩
    -- A single coevaluation gives a finite spanning family.
    refine ⟨⟨Submodule.fg_iff_exists_fin_generating_family.mpr ⟨n, v, ?_⟩⟩, ?_, ?_⟩
    · apply top_unique
      intro x _
      rw [← hV x]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · intro a b hab
      calc
        a = ∑ i, e a (v i) • w i := (hW a).symm
        _ = ∑ i, e b (v i) • w i := by rw [hab]
        _ = b := hW b
    · intro f
      refine ⟨∑ i, f (v i) • w i, ?_⟩
      ext x
      simp_rw [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, mul_comm (f _), ← smul_eq_mul, ← f.map_smul, ← map_sum, hV]
  · rintro ⟨hfin, hinj, hsurj⟩
    -- Lift the dual basis through the given evaluation map.
    let b := Module.finBasis k V
    choose w hw using fun i => hsurj (b.coord i)
    refine ⟨_, b, w, ?_, ?_⟩
    · intro x
      simp only [hw, Module.Basis.coord_apply]
      exact b.sum_repr x
    · intro y
      apply hinj
      simp only [map_sum, map_smul, hw]
      exact b.sum_dual_apply_smul_coord (e y)

private theorem trivial_coaction (k H V : Type) [Field k] [Ring H] [Bialgebra k H]
    [AddCommGroup V] [Module k V] :
    RightCoaction ((TensorProduct.mk k V H).flip 1) := by
  constructor <;> intro v <;> simp [Algebra.TensorProduct.one_def]

end OMA.P_mo_353186

open OMA.P_mo_353186 in
theorem OMA.solution : type_of% @OMA.S_mo_353186.main := by
  refine ⟨criterion, ?_⟩
  intro k H _ _ _
  refine ⟨(TensorProduct.mk k (ℕ →₀ k) H).flip 1,
    trivial_coaction k H _, fun _ => rfl, ?_⟩
  intro W _ _ e tri
  have : Module.Finite k (ℕ →₀ k) := ((criterion k _ _ e).mp tri).1
  have : Finite ℕ := Module.Finite.finite_basis
    (Finsupp.basisSingleOne : Module.Basis ℕ k (ℕ →₀ k))
  exact not_finite ℕ
