import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R2

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H1.R2.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H1.R2
-- Credit: @yuanli19960805

lemma OMA.next_prime_split {p : ℕ} (hp : p.Prime) (h : 1225 ≤ p) :
    p = 1229 ∨ 1231 ≤ p := by
  by_cases hi : 1231 ≤ p
  · exact Or.inr hi
  have hlt : p < 1231 := Nat.lt_of_not_ge hi
  left
  interval_cases p <;> first | rfl | norm_num at hp

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R2.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R2.H1
  intro closes h xs ys hfit
  obtain ⟨hxs, hys, hlen⟩ := hfit
  rcases ys with _ | ⟨⟨p, e⟩, zs⟩
  · cases hlen
  rw [List.foldr_cons] at hys
  obtain ⟨hlo, hgt, hp, hodd, he, hzs⟩ := hys
  rcases OMA.next_prime_split (p := p) hp hlo with rfl | hlarge
  · have hext := List.rel_append hxs
      (List.Forall₂.cons (a := (1229, 1, false)) (b := (1229, e))
        ⟨hp, rfl, he, by simp⟩ List.Forall₂.nil)
    have hclose := h.1 (xs ++ [(1229, e)]) zs ⟨hext, hzs, Nat.succ.inj hlen⟩
    rw [List.append_assoc] at hclose
    exact hclose
  · exact h.2 xs ((p, e) :: zs) ⟨hxs, ⟨hlarge, hgt, hp, hodd, he, hzs⟩, hlen⟩

