import OMAStatements.S_mo_155179

/-!
For a ring the two sections are left and right multiplication.
Conversely, evaluating the commutation relation at the proposed identity
gives two descriptions of a single product. These prove both distributive
laws, and commutation at arbitrary arguments gives associativity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_155179.main := by
  intro A _ _ e
  constructor
  · rintro ⟨m, honeL, honeR, hadd, hassoc⟩
    let R : A → (A →+ A) := fun b =>
      AddMonoidHom.mk' (fun a => m a b) (fun a c => hadd a c b)
    exact ⟨m, R, honeR, honeL, fun a b c => (hassoc a c b).symm⟩
  · rintro ⟨L, R, hL, hR, commute⟩
    have product (a b : A) : L a b = R b a := by
      have h := commute a b e
      rw [hR b, hL a] at h
      exact h
    refine ⟨L, fun a => (product e a).trans (hR a), hL, ?_, ?_⟩
    · intro a b c
      exact (product (a + b) c).trans
        ((map_add (R c) a b).trans (congrArg₂ (· + ·) (product a c).symm (product b c).symm))
    · intro a b c
      exact (product (L a b) c).trans
        (((commute a c b).symm).trans (congrArg (L a) (product b c).symm))
