import OMAStatements.S_mo_129058
import Mathlib.Tactic.FieldSimp

/-!
Treat an entire row as a state. A backward message sums the Gibbs weights
of all continuations from that state. In a sequence of conditional draws
the numerator's continuation weight cancels the next denominator.
-/

open OMA.S_mo_129058

namespace IsingSampler
noncomputable section

variable {h w : ℕ} (J β : ℝ) (b : Fields w)

lemma back_pos (n t : ℕ) (a : Option (Row w)) : 0 < back J β b n t a := by
  induction n generalizing t a with
  | zero => rw [back]; exact zero_lt_one
  | succ n ih =>
    rw [back]
    exact Finset.sum_pos (fun s _ => mul_pos (Real.exp_pos _) (ih _ _)) Finset.univ_nonempty

lemma transition_law (i : Fin h) (a : Option (Row w)) :
    (∀ s : Row w, 0 < transition J β b i a s) ∧
    (∑ s : Row w, transition J β b i a s) = 1 := by
  constructor
  · intro s
    exact div_pos (mul_pos (Real.exp_pos _) (back_pos J β b _ _ _)) (back_pos J β b _ _ _)
  · have hi : h - i.val = h - (i.val + 1) + 1 := by omega
    simp only [transition, div_eq_mul_inv, ← Finset.sum_mul]
    change back J β b (h - (i.val + 1) + 1) i.val a * (back J β b (h - i.val) i.val a)⁻¹ = 1
    rw [← hi]
    exact mul_inv_cancel₀ (back_pos J β b _ _ _).ne'

lemma above_zero (a : Option (Row w)) (x : Grid (h + 1) w) :
    above a x 0 = a := by
  simp [above]

lemma above_succ (a : Option (Row w)) (x : Grid (h + 1) w) (i : Fin h) :
    above a x i.succ = above (some (x 0)) (Fin.tail x) i := by
  have he : Fin.cons (α := fun _ => Option (Row w)) (some (x 0))
      (fun k : Fin h => some (Fin.tail x k)) = (fun j => some (x j)) :=
    Fin.cons_self_tail (fun j => some (x j))
  unfold above
  rw [he]
  exact Fin.cons_succ _ _ i.castSucc

/-- The unnormalized Gibbs weight of a block starting at row t, with
preceding row a. -/
def weight (t : ℕ) (a : Option (Row w)) (x : Grid h w) : ℝ :=
  Real.exp (-β * ∑ i, rowEnergy J (b (t + i.val)) (above a x i) (x i))

lemma weight_succ (t : ℕ) (a : Option (Row w)) (x : Grid (h + 1) w) :
    weight J β b t a x = Real.exp (-β * rowEnergy J (b t) a (x 0)) *
      weight J β b (t + 1) (some (x 0)) (Fin.tail x) := by
  unfold weight
  rw [Fin.sum_univ_succ, mul_add, Real.exp_add, above_zero]
  simp only [Fin.val_zero, add_zero, Fin.val_succ, above_succ]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  rw [show t + (i.val + 1) = t + 1 + i.val by omega]
  rfl

lemma partition (n t : ℕ) (a : Option (Row w)) :
    (∑ x : Grid n w, weight J β b t a x) = back J β b n t a := by
  induction n generalizing t a with
  | zero =>
    rw [Fintype.sum_unique]
    simp [weight, back]
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ => Row w)
    rw [← e.sum_comp (fun x => weight J β b t a x), Fintype.sum_prod_type, back]
    apply Finset.sum_congr rfl
    intro s _
    rw [← ih (t + 1) (some s), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    change weight J β b t a (Fin.cons (α := fun _ => Row w) s y) = _
    rw [weight_succ, Fin.cons_zero, Fin.tail_cons]

/-- The product of the conditional probabilities for a block. -/
def blockMass (t : ℕ) (a : Option (Row w)) (x : Grid h w) : ℝ :=
  ∏ i, Real.exp (-β * rowEnergy J (b (t + i.val)) (above a x i) (x i)) *
    back J β b (h - (i.val + 1)) (t + i.val + 1) (some (x i)) /
    back J β b (h - i.val) (t + i.val) (above a x i)

lemma blockMass_succ (t : ℕ) (a : Option (Row w)) (x : Grid (h + 1) w) :
    blockMass J β b t a x =
      (Real.exp (-β * rowEnergy J (b t) a (x 0)) *
        back J β b h (t + 1) (some (x 0)) / back J β b (h + 1) t a) *
      blockMass J β b (t + 1) (some (x 0)) (Fin.tail x) := by
  unfold blockMass
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, add_zero, Nat.sub_zero, Nat.add_sub_cancel, above_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [above_succ, Fin.val_succ, show t + (i.val + 1) = t + 1 + i.val by omega,
    show h + 1 - (i.val + 1) = h - i.val by omega,
    show h + 1 - (i.val + 1 + 1) = h - (i.val + 1) by omega]
  rfl

lemma telescope (t : ℕ) (a : Option (Row w)) (x : Grid h w) :
    blockMass J β b t a x = weight J β b t a x / back J β b h t a := by
  induction h generalizing t a with
  | zero => simp [blockMass, weight, back]
  | succ h ih =>
    rw [blockMass_succ, ih, weight_succ]
    have hc := (back_pos J β b h (t + 1) (some (x 0))).ne'
    have hd := (back_pos J β b (h + 1) t a).ne'
    field_simp

lemma law (x : Grid h w) :
    sampleMass J β b x = Real.exp (-β * hamiltonian J b x) / back J β b h 0 none := by
  simpa only [blockMass, sampleMass, transition, weight, hamiltonian, zero_add] using
    telescope J β b 0 none x

lemma normalizer (h : ℕ) :
    (∑ x : Grid h w, Real.exp (-β * hamiltonian J b x)) = back J β b h 0 none := by
  simpa only [weight, hamiltonian, zero_add] using partition J β b h 0 none

end
end IsingSampler

open IsingSampler

theorem OMA.solution : type_of% @OMA.S_mo_129058.main := by
  intro h w J β b
  refine ⟨?_, transition_law J β b, ?_, ?_⟩
  · simp [Fintype.card_prod, Fintype.card_option, Row]
  · simp only [law, div_eq_mul_inv, ← Finset.sum_mul, normalizer]
    exact mul_inv_cancel₀ (back_pos J β b _ _ _).ne'
  · intro x
    rw [normalizer, law]
