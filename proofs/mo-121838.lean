import OMAStatements.S_mo_121838

namespace OMA.P_mo_121838

open OMA.S_mo_121838
open scoped TensorProduct
noncomputable section

variable (K : Type) [Field K]

/-! ### The PROP of coassociative cooperations -/

theorem diag_basis (n : ℕ) (i : Fin n) :
    diagonal K n (Pi.basisFun K (Fin n) i) =
    Pi.basisFun K (Fin n) i ⊗ₜ[K] Pi.basisFun K (Fin n) i :=
  Module.Basis.constr_basis _ _ _ _

theorem diagonal_coassoc (n : ℕ) : Coassoc K (Space K n) (diagonal K n) := by
  let X := Space K n
  let d := diagonal K n
  let one : X →ₗ[K] X := LinearMap.id
  suffices (TensorProduct.assoc K X X X).toLinearMap.comp
      ((TensorProduct.map d one).comp d) = (TensorProduct.map one d).comp d from
    LinearMap.congr_fun this
  apply (Pi.basisFun K (Fin n)).ext
  intro i
  simp only [d, one, X, LinearMap.comp_apply, diag_basis,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul]

theorem transport_preserves {n m : ℕ} (g : Fin n → Fin m) :
    Preserves (diagonal K n) (diagonal K m) (transport K g) := by
  let f := transport K g
  suffices (TensorProduct.map f f).comp (diagonal K n) = (diagonal K m).comp f from
    LinearMap.congr_fun this
  apply (Pi.basisFun K (Fin n)).ext
  intro i
  simp only [f, transport, LinearMap.comp_apply, diag_basis, TensorProduct.map_tmul,
    Module.Basis.constr_basis]

/-- Slicing the first tensor factor at any specified basis coordinate. -/
def slice {n : ℕ} (i : Fin n) :
    Space K n ⊗[K] Space K n →ₗ[K] Space K n :=
  (TensorProduct.lid K (Space K n)).toLinearMap.comp
    (TensorProduct.map ((Pi.basisFun K (Fin n)).coord i) LinearMap.id)

theorem slice_pure {n : ℕ} (i : Fin n) (a b : Space K n) :
    slice K i (a ⊗ₜ[K] b) = a i • b := by
  simp [slice]

theorem slice_sum {n : ℕ} (i : Fin n) :
    slice K i (diagonal K n (∑ j, Pi.basisFun K (Fin n) j)) = Pi.basisFun K (Fin n) i := by
  simp only [map_sum, diag_basis, slice_pure]
  simp [Pi.basisFun_apply, Pi.single_apply, ite_smul]

/-- If the sum of the basis vectors is in the image of the chosen
element, each basis vector is a linear combination of the same k vectors. -/
theorem rank_bound {n k : ℕ} (a b : Fin k → Space K n)
    (h : ∑ j, a j ⊗ₜ[K] b j = diagonal K n (∑ i, Pi.basisFun K (Fin n) i)) :
    n ≤ k := by
  have hspan : Submodule.span K (Set.range b) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K (Fin n)).span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    rw [← slice_sum K i, ← h, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [slice_pure]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  simpa [Space] using finrank_le_of_span_eq_top hspan

/-- The candidate need not itself be coassociative. -/
theorem obstruction {V : Type} [AddCommGroup V] [Module K V]
    (d : V →ₗ[K] V ⊗[K] V) (g : V) :
    ∃ n : ℕ, ∀ f : V →ₗ[K] Space K n,
      Preserves d (diagonal K n) f → f g ≠ ∑ i, Pi.basisFun K (Fin n) i := by
  obtain ⟨k,a,b,hab⟩ := TensorProduct.exists_sum_tmul_eq (d g)
  refine ⟨k + 1, ?_⟩
  intro f hf hg
  have h := hf g
  rw [hab, hg, map_sum] at h
  simp only [TensorProduct.map_tmul] at h
  exact Nat.not_succ_le_self k (rank_bound K (f ∘ a) (f ∘ b) h)

/-- With no counit required the zero vector also solves the copying equation.
All nonzero solutions are basis vectors. -/
theorem copied {m : ℕ} (x : Space K m) (h : diagonal K m x = x ⊗ₜ[K] x) :
    x = 0 ∨ ∃ j, x = Pi.basisFun K (Fin m) j := by
  by_cases hx : x = 0
  · exact Or.inl hx
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hz
    exact hx (funext hz)
  right
  refine ⟨i, smul_right_injective _ hi ?_⟩
  calc
    x i • x = slice K i (diagonal K m x) := by rw [h, slice_pure]
    _ = x i • Pi.basisFun K (Fin m) i := by
      rw [diagonal, Module.Basis.constr_apply_fintype, map_sum]
      simp only [map_smul, slice_pure]
      simp [Pi.basisFun_apply, Pi.single_apply, ite_smul]

theorem classify {m n : ℕ} (f : Space K n →ₗ[K] Space K m) :
    Preserves (diagonal K n) (diagonal K m) f ↔
      ∀ i, f (Pi.basisFun K (Fin n) i) = 0 ∨
        ∃ j, f (Pi.basisFun K (Fin n) i) = Pi.basisFun K (Fin m) j := by
  constructor
  · intro hf i
    apply copied K
    rw [← hf, diag_basis, TensorProduct.map_tmul]
  · intro h
    suffices (TensorProduct.map f f).comp (diagonal K n) = (diagonal K m).comp f from
      LinearMap.congr_fun this
    apply (Pi.basisFun K (Fin n)).ext
    intro i
    simp only [LinearMap.comp_apply, diag_basis, TensorProduct.map_tmul]
    rcases h i with h | ⟨j,h⟩
    · rw [h, map_zero, TensorProduct.zero_tmul]
    · rw [h, diag_basis]

/-! ### A free right module in every arity -/

open CategoryTheory Opposite

variable {C : Type} [Category.{0} C] [Preadditive C] [CategoryTheory.Linear K C]

theorem regular (X : C) : LinearSubstitution K ((linearYoneda K C).obj X) := by
  intro A B
  constructor
  · intro f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    exact Preadditive.add_comp A B X f g h
  · intro r f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    exact CategoryTheory.Linear.smul_comp A B X r f h

variable (X : C) (M : Cᵒᵖ ⥤ ModuleCat.{0} K) (hM : LinearSubstitution K M)

/-- Send the operation f to the result of acting by f on u. -/
def act (u : M.obj (op X)) (Y : Cᵒᵖ) : (Y.unop ⟶ X) →ₗ[K] M.obj Y where
  toFun f := M.map f.op u
  map_add' f g := by rw [(hM _ _).1 f g]; rfl
  map_smul' r f := by rw [(hM _ _).2 r f]; rfl

def extend (u : M.obj (op X)) : (linearYoneda K C).obj X ⟶ M where
  app Y := ModuleCat.ofHom (act K X M hM u Y)
  naturality := by
    intro Y Z f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    change Y.unop ⟶ X at g
    change M.map (g.op ≫ f) u = M.map f (M.map g.op u)
    rw [M.map_comp, ModuleCat.comp_apply]

include hM in
theorem regular_free (u : M.obj (op X)) :
    ∃! φ : (linearYoneda K C).obj X ⟶ M, φ.app (op X) (𝟙 X) = u := by
  refine ⟨extend K X M hM u, ?_, ?_⟩
  · change M.map (𝟙 X).op u = u
    rw [op_id, M.map_id, ModuleCat.id_apply]
  · intro φ hφ
    apply NatTrans.ext
    funext Y
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change Y.unop ⟶ X at f
    have eq := ConcreteCategory.congr_hom (φ.naturality f.op) (𝟙 X)
    change φ.app Y (f ≫ 𝟙 X) = M.map f.op (φ.app (op X) (𝟙 X)) at eq
    rw [Category.comp_id, hφ] at eq
    exact eq

end

end OMA.P_mo_121838

open OMA.P_mo_121838 OMA.S_mo_121838

theorem OMA.solution : type_of% @OMA.S_mo_121838.main := by
  intro K _
  refine ⟨?_, diagonal_coassoc K, fun _ _ g => transport_preserves K g,
    fun _ _ f => classify K f, ?_⟩
  · intro C _ _ _ X
    exact ⟨regular K X, fun M h u => regular_free K X M h u⟩
  · intro V _ _ d g
    refine ⟨?_, obstruction K d g⟩
    intro h
    obtain ⟨n,hn⟩ := obstruction K d g
    obtain ⟨f,⟨hf,hg⟩,_⟩ :=
      h.2 (Space K n) (diagonal K n) (diagonal_coassoc K n) (∑ i, Pi.basisFun K (Fin n) i)
    exact hn f hf hg
