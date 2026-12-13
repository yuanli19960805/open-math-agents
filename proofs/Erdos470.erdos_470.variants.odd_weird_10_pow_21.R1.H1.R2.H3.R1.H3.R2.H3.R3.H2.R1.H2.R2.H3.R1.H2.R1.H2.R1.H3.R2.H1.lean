import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2.H1]
  intro h xs ys hshape
  obtain ⟨hx, hy, hlen⟩ := hshape
  cases ys with
  | nil => cases hlen
  | cons x ys =>
    obtain ⟨p, e⟩ := x
    simp only [List.foldr_cons] at hy
    obtain ⟨hcut, hgt, hp, ho, he, ht⟩ := hy
    by_cases heq : p = 1291
    · subst p
      have hprefix := List.rel_append hx
        (List.Forall₂.cons (a := (1291, 1, false)) (b := (1291, e))
          ⟨hp, rfl, he, by intro hfalse; cases hfalse⟩ .nil)
      have hlen' : ys.length = 2 := Nat.succ.inj hlen
      have hclose := h.1 (xs ++ [(1291, e)]) ys ⟨hprefix, ht, hlen'⟩
      rw [List.append_assoc] at hclose
      exact hclose
    · have hcut' : 1293 ≤ p := by
        change 1291 ≤ p at hcut
        obtain ⟨k, hk⟩ := ho
        change p = 2 * k + 1 at hk
        omega
      exact h.2 xs ((p, e) :: ys) ⟨hx, ⟨hcut', hgt, hp, ho, he, ht⟩, hlen⟩
