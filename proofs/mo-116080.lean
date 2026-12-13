import OMAStatements.S_mo_116080

namespace OMA.P_mo_116080

open OMA.S_mo_116080
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (e : Module.Basis (Fin 4) K V) {q : K}

/-- Read off the e_d component after applying cb = bc and the determinant
relation da = 1 + q bc to e_a. -/
theorem necessary (hq : q ≠ 0) (α β : K) (h : LeftAction e q α β) :
    α = mu q * β ∧ mu q * β = q * mu q ^ 2 := by
  obtain ⟨_, _, _, _, cb, _, da⟩ := h
  have hc := congrArg (e.coord 3) (LinearMap.congr_fun cb (e 0))
  have hd := congrArg (e.coord 3) (LinearMap.congr_fun da (e 0))
  simp [Module.End.mul_apply, actA, actB, actC, actD, -Module.Basis.constr_apply_fintype,
    smul_smul] at hc hd
  constructor
  · simpa [mul_comm α q, hq] using hd
  · rcases hc with h | h
    · rw [← h]
      ring
    · simp [h]

/-- Once those two coefficients agree, all seven relations hold. -/
theorem sufficient (hq : q ≠ 0) (α β : K) (h₁ : α = mu q * β)
    (h₂ : mu q * β = q * mu q ^ 2) : LeftAction e q α β := by
  have h₃ : mu q * (q * mu q) = mu q * β := by rw [h₂]; ring
  have hqβ : q * (β * q⁻¹) = β := by rw [mul_comm β, mul_inv_cancel_left₀ hq]
  unfold LeftAction
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply e.ext <;> intro i <;> fin_cases i <;>
    simp [Module.End.mul_apply, actA, actB, actC, actD,
      -Module.Basis.constr_apply_fintype, smul_smul, smul_add,
      hq, h₁, h₃, hqβ, mul_comm, mul_left_comm]

theorem mu_iff : mu q = 0 ↔ q ^ 2 = 1 := by
  rw [mu, sub_eq_zero, inv_pow, eq_comm, inv_eq_one]

theorem forced (hq : q ≠ 0) (ht : q ^ 2 ≠ 1) (α β : K)
    (h : LeftAction e q α β) : α = q * mu q ^ 2 ∧ β = q * mu q := by
  obtain ⟨h₁,h₂⟩ := necessary e hq α β h
  refine ⟨h₁.trans h₂, mul_left_cancel₀ (mt mu_iff.mp ht) ?_⟩
  rw [h₂]
  ring

theorem original (hq : q ≠ 0) :
    LeftAction e q (q * mu q ^ 2) (mu q) ↔ q ^ 2 = 1 := by
  constructor
  · intro h
    by_contra hq'
    have hβ := (forced e hq hq' _ _ h).2
    have h1 : (1 : K) = q :=
      mul_right_cancel₀ (mt mu_iff.mp hq') (by rw [one_mul]; exact hβ)
    simp [← h1] at hq'
  · intro h
    apply sufficient e hq <;> simp [mu_iff.mpr h]

theorem corrected (hq : q ≠ 0) :
    LeftAction e q (q * mu q ^ 2) (q * mu q) := by
  apply sufficient e hq <;> ring

/-- Power on an eigenvector. -/
theorem eigen_power (f : Module.End K V) (v : V) (r : ℕ) (c : K) (h : f v = c • v) :
    (f ^ r) v = c ^ r • v := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ']

theorem eigen_A (hq : q ≠ 0) :
    actA e q (q * mu q ^ 2) (e 0 + mu q • e 3) = q • (e 0 + mu q • e 3) := by
  have hq' : q * mu q + q⁻¹ = q := by
    rw [mu, mul_sub, mul_one, sq, mul_inv_cancel_left₀ hq, sub_add_cancel]
  have hs : q * mu q ^ 2 + mu q * q⁻¹ = q * mu q := by
    calc
      _ = (q * mu q + q⁻¹) * mu q := by ring
      _ = _ := by rw [hq']
  rw [map_add, map_smul]
  simp [actA, smul_add, smul_smul, add_assoc, ← add_smul, hs]

/-- The reduced action works for every order ≥ 2. No primitivity,
parity or characteristic restriction is required for these equations. -/
theorem reduction (hq : q ≠ 0) (r : ℕ) (hr : 2 ≤ r) (h : q ^ r = 1) :
    Reduced e q r := by
  have fix (f : Module.End K V) (v : V) (c : K)
      (hf : f v = c • v) (hc : c ^ r = 1) : (f ^ r) v = v := by
    rw [eigen_power f v r c hf, hc, one_smul]
  have hi : q⁻¹ ^ r = 1 := by rw [inv_pow, h, inv_one]
  refine ⟨?_, ?_, pow_eq_zero_of_le hr ?_, pow_eq_zero_of_le hr ?_⟩
  · let a := actA e q (q * mu q ^ 2)
    have hd : (a ^ r) (e 3) = e 3 := fix a (e 3) _ (by simp [a, actA]) hi
    have hv := fix a _ _ (eigen_A e hq) h
    rw [map_add, map_smul, hd] at hv
    apply e.ext
    intro i
    fin_cases i
    · exact add_right_cancel hv
    · exact fix a (e 1) 1 (by simp [a, actA]) (one_pow _)
    · exact fix a (e 2) 1 (by simp [a, actA]) (one_pow _)
    · exact hd
  · apply e.ext
    intro i
    fin_cases i
    · exact fix _ (e 0) q⁻¹ (by simp [actD]) hi
    · exact fix _ (e 1) 1 (by simp [actD]) (one_pow _)
    · exact fix _ (e 2) 1 (by simp [actD]) (one_pow _)
    · exact fix _ (e 3) q (by simp [actD]) h
  · apply e.ext
    intro i
    fin_cases i <;> simp [sq, Module.End.mul_apply, actB]
  · apply e.ext
    intro i
    fin_cases i <;> simp [sq, Module.End.mul_apply, actC]

end

end OMA.P_mo_116080

open OMA.P_mo_116080

theorem OMA.solution : type_of% @OMA.S_mo_116080.main := by
  intro F W _ _ _ v t ht
  refine ⟨?_, forced v ht, original v ht, corrected v ht, reduction v ht⟩
  intro α β
  exact ⟨necessary v ht α β, fun h => sufficient v ht α β h.1 h.2⟩
