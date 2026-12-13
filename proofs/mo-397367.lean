import OMAStatements.S_mo_397367

open OMA.S_mo_397367

namespace OMA.Mo397367

lemma labels : ∀ x y : Fin 5, x.val + y.val ≤ 4 →
    (x.val % 3 = y.val % 3 ↔ ∃ i, label i = (x.val,y.val)) := by decide +kernel

lemma closed : ∀ (i j : Label) (x y : Fin 5), x.val % 3 ≠ y.val % 3 →
    su3 4 (label i) (label j) (x.val,y.val) = 0 := by decide +kernel

lemma computed : fusion = table := by
  have h : ∀ i j k, fusion i j k = table i j k := by decide +kernel
  exact funext fun i => funext fun j => funext (h i j)

lemma assoc : ∀ a b c d, paths table a b c d = ∑ e, table b c e * table a e d :=
  by decide +kernel

lemma entries : total table = 1372 := by decide +kernel

lemma nonunit : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, positions table a.succ b.succ c.succ) = 1218 :=
  by decide +kernel

lemma basic :
    (∀ i j, table 0 i j = if i = j then 1 else 0) ∧
    (∀ i j, table i j 0 = if j = dual i then 1 else 0) ∧
    (∀ i j k, table i j k = table j i k) ∧
    (∀ i j k, table i j k = table (dual i) k j) ∧
    table 1 1 1 = 2 ∧ (∀ i j k, 1 < table i j k ↔ i = 1 ∧ j = 1 ∧ k = 1) := by
  decide +kernel

variable {I J : Type*} [Fintype I] [Fintype J]

lemma rank_bound (N : I → I → I → ℕ) (hn : ∀ a b, ∃ c, 0 < N a b c) :
    (Fintype.card I)^3 ≤ total N := by
  have hp (a b c : I) : 1 ≤ positions N a b c := by
    obtain ⟨e,he⟩ := hn a b
    obtain ⟨d,hd⟩ := hn e c
    have h : 0 < paths N a b c d := lt_of_lt_of_le (Nat.mul_pos he hd)
      (Finset.single_le_sum (f := fun x => N a b x * N x c d)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
    exact le_trans (Nat.pow_le_pow_left (show 1 ≤ paths N a b c d from h) 2)
      (Finset.single_le_sum (f := fun x => (paths N a b c x)^2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
  calc
    _ = ∑ _a : I, ∑ _b : I, ∑ _c : I, (1 : ℕ) := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => hp a b c

lemma full_size (N : I → I → I → ℕ) (hn : ∀ a b, ∃ c, 0 < N a b c)
    (hr : 12 ≤ Fintype.card I) : 1372 ≤ total N :=
  le_trans (by decide : 1372 ≤ 12^3) ((Nat.pow_le_pow_left hr 3).trans (rank_bound N hn))

lemma product_count (N : I → I → I → ℕ) (M : J → J → J → ℕ) :
    total (productRule N M) = total N * total M := by
  have hsum (f : I → ℕ) (g : J → ℕ) :
      (∑ a : I × J, f a.1 * g a.2) = (∑ i, f i) * ∑ j, g j := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hp (a b c d : I × J) :
      paths (productRule N M) a b c d = paths N a.1 b.1 c.1 d.1 * paths M a.2 b.2 c.2 d.2 := by
    simp only [paths, productRule]
    rw [← hsum]
    exact Fintype.sum_congr _ _ fun e => by ring
  have hx (a b c : I × J) :
      positions (productRule N M) a b c = positions N a.1 b.1 c.1 * positions M a.2 b.2 c.2 := by
    simp only [positions, hp, mul_pow]
    exact hsum (fun d => (paths N a.1 b.1 c.1 d)^2) (fun d => (paths M a.2 b.2 c.2 d)^2)
  unfold total
  rw [← hsum]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [← hsum]
  refine Fintype.sum_congr _ _ fun b => ?_
  rw [← hsum]
  exact Fintype.sum_congr _ _ fun c => hx a b c

open scoped InnerProductSpace ComplexConjugate

variable (N : I → I → I → ℕ) (S : J → EuclideanSpace ℂ I) (w : J → ℂ)

omit [Fintype J] in
/-- Evaluating a threefold fusion product at a normalized character. -/
lemma eval_paths (hm : ∀ j a b, (∑ c, (N a b c : ℂ) * S j c) = w j * S j a * S j b)
    (a b c : I) (j : J) :
    (∑ d, (paths N a b c d : ℂ) * S j d) = w j^2 * S j a * S j b * S j c := by
  simp only [paths, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hm]
  calc
    _ = (∑ e, (N a b e : ℂ) * S j e) * w j * S j c := by
      simp only [Finset.sum_mul]
      exact Fintype.sum_congr _ _ fun e => by ring
    _ = _ := by rw [hm]; ring

lemma pointwise (ho : Orthonormal ℂ S)
    (hm : ∀ j a b, (∑ c, (N a b c : ℂ) * S j c) = w j * S j a * S j b)
    (a b c : I) :
    (∑ j, ‖w j‖^4 * ‖S j a‖^2 * ‖S j b‖^2 * ‖S j c‖^2) ≤ (positions N a b c : ℝ) := by
  let x : EuclideanSpace ℂ I := WithLp.toLp 2 (fun d => (paths N a b c d : ℂ))
  have h (j : J) : ‖⟪S j, x⟫_ℂ‖^2 =
      ‖w j‖^4 * ‖S j a‖^2 * ‖S j b‖^2 * ‖S j c‖^2 := by
    rw [norm_inner_symm, PiLp.inner_apply]
    simp only [RCLike.inner_apply, x, map_natCast]
    simp_rw [mul_comm (S j _)]
    rw [eval_paths N S w hm a b c j]
    simp only [norm_mul, norm_pow, mul_pow]
    ring
  have hle := ho.sum_inner_products_le (s := Finset.univ) x
  simp_rw [h] at hle
  rw [EuclideanSpace.norm_sq_eq] at hle
  simpa only [x, PiLp.toLp_apply, Complex.norm_natCast, positions, Nat.cast_sum, Nat.cast_pow] using hle

lemma weight_bound (ho : Orthonormal ℂ S)
    (hm : ∀ j a b, (∑ c, (N a b c : ℂ) * S j c) = w j * S j a * S j b) :
    (∑ j, ‖w j‖^4) ≤ (total N : ℝ) := by
  have hn (j : J) : (∑ a, ‖S j a‖^2) = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, ho.norm_eq_one, one_pow]
  have h (a b : I) :
      (∑ j, ‖w j‖^4 * ‖S j a‖^2 * ‖S j b‖^2) ≤ ∑ c, (positions N a b c : ℝ) := by
    have ht := Finset.sum_le_sum (s := Finset.univ)
      (fun c _ => pointwise N S w ho hm a b c)
    rw [Finset.sum_comm] at ht
    simpa only [← Finset.mul_sum, hn, mul_one] using ht
  have g (a : I) :
      (∑ j, ‖w j‖^4 * ‖S j a‖^2) ≤ ∑ b, ∑ c, (positions N a b c : ℝ) := by
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun b _ => h a b)
    rw [Finset.sum_comm] at ht
    simpa only [← Finset.mul_sum, hn, mul_one] using ht
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun a _ => g a)
  rw [Finset.sum_comm] at ht
  simpa only [← Finset.mul_sum, hn, mul_one, total, Nat.cast_sum] using ht

lemma bound_rows (ho : Orthonormal ℂ S)
    (hm : ∀ j a b, (∑ c, (N a b c : ℂ) * S j c) = w j * S j a * S j b)
    (B : ℕ) (hw : ∀ j, B ≤ ‖w j‖^2) :
    Fintype.card J * B^2 ≤ total N := by
  have h : ((Fintype.card J * B^2 : ℕ) : ℝ) ≤ (total N : ℝ) := by
    calc
      _ = ∑ _j : J, (B : ℝ)^2 := by simp
      _ ≤ ∑ j, ‖w j‖^4 := Finset.sum_le_sum fun j _ => by
        rw [show 4 = 2 * 2 by decide, pow_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hw j) 2
      _ ≤ _ := weight_bound N S w ho hm
  exact_mod_cast h

lemma small_comparison (ho : Orthonormal ℂ S)
    (hm : ∀ j a b, (∑ c, (N a b c : ℂ) * S j c) = w j * S j a * S j b)
    (h : (Fintype.card J = 1 ∧ ∀ j, 38 ≤ ‖w j‖^2) ∨
      (Fintype.card J = 2 ∧ ∀ j, 27 ≤ ‖w j‖^2) ∨
      (Fintype.card J = 4 ∧ ∀ j, 24 ≤ ‖w j‖^2)) :
    1372 ≤ total N := by
  rcases h with ⟨hc, hw⟩ | ⟨hc, hw⟩ | ⟨hc, hw⟩
  · have he := bound_rows N S w ho hm 38 (by simpa using hw)
    rw [hc] at he
    omega
  · have he := bound_rows N S w ho hm 27 (by simpa using hw)
    rw [hc] at he
    omega
  · have he := bound_rows N S w ho hm 24 (by simpa using hw)
    rw [hc] at he
    omega

end OMA.Mo397367

open OMA.Mo397367

theorem OMA.solution : type_of% @OMA.S_mo_397367.main := by
  rw [computed]
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_, rfl, basic, assoc, entries, nonunit,
    ?_, ?_, ?_⟩
  · intro x y h
    exact labels ⟨x, by omega⟩ ⟨y, by omega⟩ h
  · intro i j x y h
    exact closed i j ⟨x, by omega⟩ ⟨y, by omega⟩
  · intro X _ N hn
    exact ⟨rank_bound N hn, full_size N hn⟩
  · intro X Y _ _ N M
    exact product_count N M
  · intro X Y _ _ N S w ho hm
    exact ⟨weight_bound N S w ho hm, bound_rows N S w ho hm, small_comparison N S w ho hm⟩
